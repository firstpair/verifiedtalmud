import VerifiedTalmud.Catalog
/-! 41a:13–16. The first flag marks that the witnesses to the goring were refuted as conspirators, the second that the refuters were themselves refuted. Rav Aha son of Rav Ika says the refuters were proven conspirators, so the original testimony stands and the ox is forewarned. The first flag marks that a goring ox is in his herd, the second that it is identified. Ravina says the witnesses knew the owner but not the ox; he is told that he has a goring ox among his cattle and must guard all of them. Ravina is taken to be the catalog’s plain Ravina. -/
namespace Talmud.GuardTheWholeHerd
open Catalog

def paragraph13 : List String := ["רב", "אחא", "בריה", "דרב", "איקא", "אמר", "כגון", "שהוזמו", "זוממי", "זוממין"]
def paragraph14 : List String := ["הניחא", "אי", "לייעודי", "תורא", "בעינן", "שפיר", "אלא", "אי", "לייעודי", "גברא", "בעינן", "מימר", "אמר", "ליה", "לא", "הוה", "ידענא", "כגון", "דאמרי", "כל", "אימת", "דקטיל", "תוריה", "גביה", "הוה", "קאי"]
def paragraph15 : List String := ["רבינא", "אמר", "במכירין", "את", "בעל", "השור", "ואין", "מכירין", "את", "השור"]
def paragraph16 : List String := ["מאי", "ה\"ל", "למעבד", "משום", "דאמרי", "ליה", "תורא", "נגחנא", "אית", "לך", "בבקרך", "איבעי", "לך", "נטורי", "כולי", "בקרך:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev testimonyStands (refuted refutersRefuted : Bool) := !refuted || refutersRefuted
abbrev mustGuardAll (goringOxInHerd identified : Bool) := goringOxInHerd && !identified

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-iqa» then decide ((words.drop 0).take 5 = ["רב", "אחא", "בריה", "דרב", "איקא"]) else
  if p = «ravina-(i)» then decide ((words.drop 36).take 1 = ["רבינא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 6).take 4 = ["כגון", "שהוזמו", "זוממי", "זוממין"]) ∧
    (testimonyStands true true = true ∧ testimonyStands true false = false ∧ testimonyStands false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-aha-b-rav-iqa» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 52).take 10 = ["תורא", "נגחנא", "אית", "לך", "בבקרך", "איבעי", "לך", "נטורי", "כולי", "בקרך:"]) ∧
    (mustGuardAll true false = true ∧ mustGuardAll true true = false ∧ mustGuardAll false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.GuardTheWholeHerd
