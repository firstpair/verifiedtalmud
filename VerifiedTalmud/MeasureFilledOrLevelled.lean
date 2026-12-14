import VerifiedTalmud.Catalog
/-! 153b:5–6. The first flag marks a full bowl, the second that something was added; like honey pushed out by the nuts, the decrees displace Torah, so the measure was levelled. On Rabbi Eliezer’s view the basket still holds the mustard seeds, so the decrees endure however many were added. ר"א is read as Rabbi Eliezer, who is paired with Rabbi Yehoshua here and in the English. -/
namespace Talmud.MeasureFilledOrLevelled
open Catalog

def paragraph5 : List String := ["תניא", "ר\"א", "אומר", "בו", "ביום", "גדשו", "סאה", "ר'", "יהושע", "אומר", "בו", "ביום", "מחקו", "סאה"]
def paragraph6 : List String := ["תניא", "משל", "דר\"א", "למה", "הדבר", "דומה", "לקופה", "מלאה", "קישואין", "ודילועין", "אדם", "נותן", "לתוכה", "חרדל", "והיא", "מחזקת", "משל", "דר'", "יהושע", "למה", "הדבר", "דומה", "לעריבה", "מלאה", "דבש", "נותן", "לתוכה", "רימונים", "ואגוזים", "והיא", "מקיאה"]

def words : List String := paragraph5 ++ paragraph6
abbrev decreesEndure (followsEliezer : Bool) (addedRules : Nat) : Bool := followsEliezer || addedRules == 0
abbrev honeyExpelled (bowlFull added : Bool) := bowlFull && added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 15).take 2 = ["משל", "דר\"א"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 7).take 3 = ["ר'", "יהושע", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 10).take 4 = ["בו", "ביום", "מחקו", "סאה"]) ∧
    (honeyExpelled true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 20).take 4 = ["לקופה", "מלאה", "קישואין", "ודילועין"]) ∧
    (decreesEndure true 18 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MeasureFilledOrLevelled
