import VerifiedTalmud.Catalog
/-! 162b:7. After Ḥizkiya’s ruling on filling a gap, consider a blank area. Use the combined spacing allowance for the pair without assigning a particular script. A gap exactly two letter heights deep falls between the tests whenever the allowance is positive. Rav Naḥman bar Yitzḥak requires usable writing room. Compare the thresholds with and without the extra space. Equal or larger than the inclusive threshold fails both tests. -/
namespace Talmud.WritingRoomBetweenTextAndWitnesses
open Catalog

def words : List String := ["איבעיא", "להו", "שני", "שיטין", "שאמרו"]
def context162bp5 : List String := ["מסייע", "ליה", "לחזקיה", "דאמר", "חזקיה", "מלאהו", "בקרובים", "כשר"]
def context163ap2 : List String := ["א\"ר", "נחמן", "בר", "יצחק", "מסתברא", "דהן", "ואוירן", "דאי", "סלקא", "דעתך", "הן", "ולא", "אוירן", "שיטה", "אחת", "בלא", "אוירה", "למאי", "חזיא", "אלא", "ש\"מ", "הן", "ואוירן", "שמע", "מינה"]
def context163ap1 : List String := ["הן", "ואוירן", "או", "דלמא", "הן", "ולא", "אוירן"]


def linePair (ink spaceAllowance : Nat) := 2 * ink + spaceAllowance

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((context162bp5.drop 3).take 2 = ["דאמר", "חזקיה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((context163ap2.drop 1).take 3 = ["נחמן", "בר", "יצחק"]) else
  false

theorem threshold (h s : Nat) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 0).take 4 = ["איבעיא", "להו", "שני", "שיטין"]) ∧
    (0 < s → linePair h 0 ≤ 2*h ∧ 2*h < linePair h s) := by
  refine ⟨by decide, ?_⟩
  unfold linePair
  omega

theorem usable (gap h s : Nat) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (context163ap1.drop 0).take 7 = ["הן", "ואוירן", "או", "דלמא", "הן", "ולא", "אוירן"] ∧
     (words.drop 2).take 3 = ["שני", "שיטין", "שאמרו"]) ∧
    ((linePair h 0 ≤ gap ∧ ¬ linePair h s ≤ gap) ↔ 2*h ≤ gap ∧ gap < 2*h+s) := by
  refine ⟨by decide, ?_⟩
  unfold linePair
  omega

end Talmud.WritingRoomBetweenTextAndWitnesses
