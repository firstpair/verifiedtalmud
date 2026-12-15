import VerifiedTalmud.Catalog
/-! 49a:5–6. The first flag says the verse requires that he himself take and bring, the second that he scooped it himself. If only full hands are required, the handful suffices; if taking and bringing are required, it does not. The dilemma stands. The first flag says the incense was scooped by the High Priest who died, the second that his scooping remains valid for a successor. Rabbi Ḥanina answers that the early Sages already asked this. Plain Rabbi Ḥanina is taken to be Rabbi Ḥanina bar Ḥama. -/
namespace Talmud.HandfulPlacedByAnotherPriest
open Catalog

def paragraph5 : List String := ["בעי", "רב", "פפא", "חפן", "חבירו", "ונתן", "לתוך", "חפניו", "מהו", "מלא", "חפניו", "בעינן", "והא", "איכא", "או", "דילמא", "ולקח", "והביא", "בעינן", "והא", "ליכא", "תיקו"]
def paragraph6 : List String := ["בעי", "רבי", "יהושע", "בן", "לוי", "חפן", "ומת", "מהו", "שיכנס", "אחר", "בחפינתו", "א\"ר", "חנינא", "בא", "וראה", "שאלת", "הראשונים"]

def words : List String := paragraph5 ++ paragraph6
abbrev satisfied (needsTakeAndBring selfScooped : Bool) : Bool := !needsTakeAndBring || selfScooped
abbrev entersWithHandful (scoopedByFirst sameHandfulValid : Bool) : Bool := !scoopedByFirst || sameHandfulValid

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 23).take 4 = ["רבי", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 34).take 1 = ["חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 9).take 5 = ["מלא", "חפניו", "בעינן", "והא", "איכא"]) ∧
    (satisfied false s = true ∧ satisfied true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 27).take 6 = ["חפן", "ומת", "מהו", "שיכנס", "אחר", "בחפינתו"]) ∧
    (entersWithHandful true v = v ∧ entersWithHandful false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.HandfulPlacedByAnotherPriest
