import VerifiedTalmud.Catalog
/-! 113a:1–2. The flags mark produce bought with tithe money that became impure and a ruling that follows Rabbi Yehuda, who requires burial. The anonymous mishna is taken to follow him, so redemption is excluded. The first flag marks a capacity of the wall that is only rabbinic (admitting produce), the second that the walls still stand. The rabbinic capacity holds only while the walls stand; the Torah capacity holds regardless. -/
namespace Talmud.WallsAndRedemptionInIdolatrousCity
open Catalog

def paragraph1 : List String := ["וליפרקיה", "דתנן", "הלקוח", "בכסף", "מעשר", "שנטמא", "יפדה", "כר\"י", "דאמר", "יקבר", "אי", "הכי", "מאי", "איריא", "עיר", "הנדחת", "אפילו", "דעלמא", "נמי"]
def paragraph2 : List String := ["אלא", "לעולם", "בטהור", "וכגון", "דנפול", "מחיצות", "וכדרבא", "דאמר", "רבא", "מחיצה", "לאכול", "דאורייתא", "לקלוט", "דרבנן", "וכי", "גזור", "רבנן", "כי", "אתנהו", "למחיצה", "כי", "ליתנהו", "למחיצה", "לא:"]

def words : List String := paragraph1 ++ paragraph2
abbrev redeemable (becameImpure followsYehuda : Bool) := becameImpure && !followsYehuda
abbrev decreeHolds (rabbinicOnly wallsStanding : Bool) := !rabbinicOnly || wallsStanding

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 26).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 5 = ["הלקוח", "בכסף", "מעשר", "שנטמא", "יפדה"]) ∧
    (redeemable true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 28).take 5 = ["מחיצה", "לאכול", "דאורייתא", "לקלוט", "דרבנן"]) ∧
    (decreeHolds false w = true ∧ (decreeHolds true w = true ↔ w = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WallsAndRedemptionInIdolatrousCity
