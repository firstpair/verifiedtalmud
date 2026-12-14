import VerifiedTalmud.Catalog
/-! 106a:5. The mishna has the forgetful vower bring the five kinds of meal offering. The questioner, a Rav Kahana whose identity is not settled here, adds one. The flag marks an accompanying offering. Rava’s statement lets one volunteer it on any day. -/
namespace Talmud.LibationMealOfferingDoubt
open Catalog

def words : List String := ["אמר", "ליה", "רב", "כהנא", "לרב", "אשי", "והא", "איכא", "לספוקה", "במנחת", "נסכים", "דאמר", "רבא", "מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]

abbrev mayVolunteer (withAnimal : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (kinds : Nat) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["והא", "איכא", "לספוקה", "במנחת", "נסכים"]) ∧
    (kinds = 5 → kinds + 1 = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 13).take 6 = ["מתנדב", "אדם", "מנחת", "נסכים", "בכל", "יום"]) ∧
    (mayVolunteer a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.LibationMealOfferingDoubt
