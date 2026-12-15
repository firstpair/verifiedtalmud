import VerifiedTalmud.Catalog
/-! 7a:11–13. The flags mark a wall valid for the sukka and a Shabbat falling during the festival. Since it is a wall for the sukka it is a partition for that Shabbat (the English adds that this holds only on the Shabbat of the festival). Reeds are joined only when the gap is under three handbreadths, and a Shabbat partition needs more standing than breached, which a sukka does not; so the “since” argument does not carry over. -/
namespace Talmud.SukkaWallAsShabbatPartition
open Catalog

def paragraph11 : List String := ["שתים", "כהלכתן", "כו':", "אמר", "רבא", "וכן", "לשבת", "מגו", "דהויא", "דופן", "לענין", "סוכה", "הויא", "דופן", "לענין", "שבת"]
def paragraph12 : List String := ["איתיביה", "אביי", "ומי", "אמרינן", "מגו", "והתניא", "דופן", "סוכה", "כדופן", "שבת", "ובלבד", "שלא", "יהא", "בין", "קנה", "לחברו", "שלשה", "טפחים"]
def paragraph13 : List String := ["ויתירה", "שבת", "על", "סוכה", "שהשבת", "אינה", "נתרת", "אלא", "בעומד", "מרובה", "על", "הפרוץ", "מה", "שאין", "כן", "בסוכה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev countsForShabbat (sukkaWall festivalShabbat : Bool) : Bool := sukkaWall && festivalShabbat
abbrev joined (gap : Nat) : Prop := gap < 3
abbrev shabbatPartition (standing breached : Nat) : Prop := standing > breached

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 2 = ["אמר", "רבא"]) else
  if p = «abaye» then decide ((words.drop 16).take 2 = ["איתיביה", "אביי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 9 = ["מגו", "דהויא", "דופן", "לענין", "סוכה", "הויא", "דופן", "לענין", "שבת"]) ∧
    (countsForShabbat true f = f ∧ countsForShabbat false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (g b : Nat) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 8 = ["ובלבד", "שלא", "יהא", "בין", "קנה", "לחברו", "שלשה", "טפחים"]) ∧
    (¬ joined (g + 3) ∧ joined 2 ∧ shabbatPartition (b + 1) b ∧ ¬ shabbatPartition b b) := by
  refine ⟨by decide, ?_⟩
  unfold joined shabbatPartition
  omega

end Talmud.SukkaWallAsShabbatPartition
