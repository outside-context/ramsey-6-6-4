/-!
Data and pure-kernel decidable checker for the `PGL(2, 631)`-invariant
`(6, 6; 4)`-coloring of `L_631 = F_631 ∪ {∞}` (632 points).
-/

namespace Ramsey664

def qVal : Nat := 631
def repList : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32, 33, 34, 37, 38, 39, 40, 41, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 65, 66, 67, 68, 72, 73, 74, 75, 76, 77, 78, 82, 85, 107, 108, 109, 115, 116, 117, 118, 119, 120, 128, 129, 130, 131, 132, 133, 134, 135, 140, 141, 144, 145, 146, 147, 157, 161, 165, 171, 175, 181, 186, 189, 190, 195, 198, 201, 202, 203, 212, 213, 217]

def colChunk (k : Nat) : Nat := (cond (Nat.blt k 5) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 10891512905099505012 18290505559128996459) (cond (Nat.blt k 3) 5433776109181551000 (cond (Nat.blt k 4) 15615302002838816981 10534695294013922614))) (cond (Nat.blt k 7) (cond (Nat.blt k 6) 3952321445159437976 11913751420884261466) (cond (Nat.blt k 8) 9093617871842626093 (cond (Nat.blt k 9) 15252775051788774999 26299364119243977))))
def invChunk (k : Nat) : Nat := (cond (Nat.blt k 16) (cond (Nat.blt k 8) (cond (Nat.blt k 4) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 730626889084302214363795364485458243418958208033429441741824 280171294666851563217118662462099064014523272311798270354716) (cond (Nat.blt k 3) 386458828158461732932159161642319470008726178183616225708174 12691098824810123706502594417333151305218498451873705799985)) (cond (Nat.blt k 6) (cond (Nat.blt k 5) 80438551689084187299990257764866235970567549880343903833159 632607215348089574384716778218147840888755067471594118997175) (cond (Nat.blt k 7) 449730966559061475866119581110003964429576721661142690740692 199304423391647169578272608726730919164228609679978345730359))) (cond (Nat.blt k 12) (cond (Nat.blt k 10) (cond (Nat.blt k 9) 769004852845708025517100055735906717907806729486684870921567 786729880328370437164578998558841903453790634569474040525112) (cond (Nat.blt k 11) 266861442133046592054032180822116814977365292305800763932055 887433239640234846738408507411377733037675550667969198777714)) (cond (Nat.blt k 14) (cond (Nat.blt k 13) 210594457363361597958461308723609813227442430647428412054762 379984685733313296886677204106848451446083973414550261624024) (cond (Nat.blt k 15) 510069711684163254897473528466970729455833069901829330043351 708324352256547524075190574843613921647064534458855408711741)))) (cond (Nat.blt k 24) (cond (Nat.blt k 20) (cond (Nat.blt k 18) (cond (Nat.blt k 17) 295948689129039118112942958332046028139430429470682846100971 899571116091890632367864905855404056955706468231995152603561) (cond (Nat.blt k 19) 499672057496274133685929411881391723965325239379429096332444 884370047604329871118943635349414354844694512821712846902453)) (cond (Nat.blt k 22) (cond (Nat.blt k 21) 593790689669056434019368025592360010414581560686369979249159 36224079499466741144375184298815136163396776898440944684346) (cond (Nat.blt k 23) 17357538741316317108757694463372883108286307084668305159353 776139190408446467088977313195982890739231673089876361113969))) (cond (Nat.blt k 28) (cond (Nat.blt k 26) (cond (Nat.blt k 25) 682947999855492431840896248059512007932219269041740209190005 627813207535546009656016776238457455817261660573974224117025) (cond (Nat.blt k 27) 76147513222260988568900846717342594634855742933339880302700 756576434086234491124803343026109676793041420046236199689320)) (cond (Nat.blt k 30) (cond (Nat.blt k 29) 285991585689396703142674118912906519090472692790218144622119 217292792694629132566970389777846495856712402169733124990484) (cond (Nat.blt k 31) 577642079130811524407161277927141283296214513064563996382554 799010083689146759829597984980140)))))
def repChunk (k : Nat) : Nat := (cond (Nat.blt k 5) (cond (Nat.blt k 2) (cond (Nat.blt k 1) 9223253183298535420 141924960915717918) (cond (Nat.blt k 3) 7214916283195666687 (cond (Nat.blt k 4) 36703816 0))) (cond (Nat.blt k 7) (cond (Nat.blt k 6) 0 0) (cond (Nat.blt k 8) 0 (cond (Nat.blt k 9) 0 0))))

def colBit (a : Nat) : Bool := Nat.beq (((colChunk (a / 64)) / (2 ^ (a % 64))) % 2) 1
def invNat (a : Nat) : Nat := ((invChunk (a / 20)) / (2 ^ (10 * (a % 20)))) % 1024
def isRep (a : Nat) : Bool := Nat.beq (((repChunk (a / 64)) / (2 ^ (a % 64))) % 2) 1

structure Cand where
  y : Nat
  invY : Nat
  invYm1 : Nat

def candAt (x xm1 x_over_xm1 : Nat) (c : Bool) (y : Nat) : List Cand :=
  match Nat.blt y 2 || !Nat.blt y qVal || Nat.beq y x with
  | true => []
  | false =>
    match Bool.xor (colBit y) c with
    | true => []
    | false =>
      let invY := invNat y
      match Bool.xor (colBit ((x * invY) % qVal)) c with
      | true => []
      | false =>
        let ym1 := y - 1
        match Bool.xor (colBit (((x_over_xm1 * ym1) % qVal * invY) % qVal)) c with
        | true => []
        | false =>
          let invYm1 := invNat ym1
          match Bool.xor (colBit ((xm1 * invYm1) % qVal)) c with
          | true => []
          | false => [⟨y, invY, invYm1⟩]

def collectTree (x xm1 x_over_xm1 : Nat) (c : Bool) : Nat → Nat → List Cand
  | 0, y => candAt x xm1 x_over_xm1 c y
  | depth + 1, lo =>
    let half := 2 ^ depth
    match Nat.blt (lo + half) qVal with
    | true => collectTree x xm1 x_over_xm1 c depth lo ++ collectTree x xm1 x_over_xm1 c depth (lo + half)
    | false => collectTree x xm1 x_over_xm1 c depth lo

def pairBad (x y ym1 y_over_ym1 y_m_x : Nat) (c : Bool) (cz : Cand) : Bool :=
  let z := cz.y
  match Bool.xor (colBit ((y * cz.invY) % qVal)) c with
  | true => false
  | false =>
    let zm1 := z - 1
    match Bool.xor (colBit ((ym1 * cz.invYm1) % qVal)) c with
    | true => false
    | false =>
      match Bool.xor (colBit (((y_over_ym1 * zm1) % qVal * cz.invY) % qVal)) c with
      | true => false
      | false =>
        let z_m_x := (z + qVal - x) % qVal
        let z_m_y := z - y
        match Bool.xor (colBit ((z_m_x * invNat z_m_y) % qVal)) c with
        | true => false
        | false =>
          let inv_ymx := invNat y_m_x
          let num5 := (y * z_m_x) % qVal
          let inv_d5 := (cz.invY * inv_ymx) % qVal
          match Bool.xor (colBit ((num5 * inv_d5) % qVal)) c with
          | true => false
          | false =>
            let num6 := (ym1 * z_m_x) % qVal
            let inv_d6 := (cz.invYm1 * inv_ymx) % qVal
            !(Bool.xor (colBit ((num6 * inv_d6) % qVal)) c)

def anyBad (x y ym1 y_over_ym1 y_m_x : Nat) (c : Bool) : List Cand → Bool
  | [] => false
  | cz :: rest =>
    match pairBad x y ym1 y_over_ym1 y_m_x c cz with
    | true => true
    | false => anyBad x y ym1 y_over_ym1 y_m_x c rest

def checkPairs (x : Nat) (c : Bool) : List Cand → Bool
  | [] => true
  | cy :: rest =>
    let y := cy.y
    let ym1 := y - 1
    let y_over_ym1 := (y * cy.invYm1) % qVal
    let y_m_x := (y + qVal - x) % qVal
    match anyBad x y ym1 y_over_ym1 y_m_x c rest with
    | true => false
    | false => checkPairs x c rest

def checkRep (x : Nat) : Bool :=
  let c := colBit x
  let xm1 := x - 1
  let x_over_xm1 := (x * invNat xm1) % qVal
  checkPairs x c (collectTree x xm1 x_over_xm1 c 10 0)

-- Binary-tree universal checker over [0, 2^depth) capped at qVal
def allTree (f : Nat → Bool) : Nat → Nat → Bool
  | 0, a => match Nat.blt a qVal with | true => f a | false => true
  | depth + 1, lo =>
    let half := 2 ^ depth
    match Nat.blt (lo + half) qVal with
    | true => allTree f depth lo && allTree f depth (lo + half)
    | false => allTree f depth lo

def checkInvProp (a : Nat) : Bool :=
  match Nat.beq a 0 with
  | true => true
  | false => Nat.beq ((a * invNat a) % qVal) 1 && Nat.blt (invNat a) qVal

def checkColInvProp (a : Nat) : Bool :=
  match Nat.blt a 2 with
  | true => true
  | false =>
    let ia := invNat a
    let oma := (qVal + 1 - a) % qVal
    Nat.beq (if colBit ia then 1 else 0) (if colBit a then 1 else 0) &&
    Nat.beq (if colBit oma then 1 else 0) (if colBit a then 1 else 0)

def checkOrbitRepProp (a : Nat) : Bool :=
  match Nat.blt a 2 with
  | true => true
  | false =>
    let ia := invNat a
    let oma := (qVal + 1 - a) % qVal
    let ioma := invNat oma
    let am1 := a - 1
    let iam1 := invNat am1
    isRep a || isRep ia || isRep oma || isRep ioma ||
    isRep ((a * iam1) % qVal) || isRep ((am1 * ia) % qVal)

def checkIsRepMem (a : Nat) : Bool :=
  match isRep a with
  | false => true
  | true => repList.elem a

theorem invProp_ok : allTree checkInvProp 10 0 = true := rfl
theorem colInvProp_ok : allTree checkColInvProp 10 0 = true := rfl
theorem orbitRepProp_ok : allTree checkOrbitRepProp 10 0 = true := rfl
theorem isRepMem_ok : allTree checkIsRepMem 10 0 = true := rfl

end Ramsey664
