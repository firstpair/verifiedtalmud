import VerifiedTalmud.Catalog
/-! 22a:16–17. Rav Pappa explains why this needed stating by the case of a hunters’ shelter. The flag marks a peaceful passage, with Pharaoh Necho as the example in which King Josiah fell. -/
namespace Talmud.LooseBeastAndPeacefulSword
open Catalog

def paragraph16 : List String := ["גופא", "עלתה", "לגג", "ונטלה", "תינוק", "מעריסה", "משולחת", "פשיטא", "אמר", "רב", "פפא", "ככוכי", "דציידי:"]
def paragraph17 : List String := ["על", "החרב", "וכו'", "ת\"ר", "חרב", "שאמרו", "אינו", "צריך", "לומר", "חרב", "שאינו", "של", "שלום", "אלא", "אפילו", "חרב", "של", "שלום", "שאין", "לך", "חרב", "של", "שלום", "יותר", "מפרעה", "נכה", "ואעפ\"כ", "נכשל", "בה", "המלך", "יאשיהו", "שנאמר"]

def words : List String := paragraph16 ++ paragraph17
abbrev sent (snatchedFromRoof : Bool) := snatchedFromRoof
abbrev alarm (_peaceful : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 1 = ["פפא"]) else
  if p = «pharaoh-necho-ii» then decide ((words.drop 37).take 2 = ["מפרעה", "נכה"]) else
  if p = «josiah» then decide ((words.drop 43).take 1 = ["יאשיהו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «pharaoh-necho-ii» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 1).take 6 = ["עלתה", "לגג", "ונטלה", "תינוק", "מעריסה", "משולחת"]) ∧
    (sent r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «pharaoh-necho-ii» = true ∧
     inPassage «josiah» = true ∧
     (words.drop 26).take 5 = ["אלא", "אפילו", "חרב", "של", "שלום"]) ∧
    (alarm a = alarm b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.LooseBeastAndPeacefulSword
