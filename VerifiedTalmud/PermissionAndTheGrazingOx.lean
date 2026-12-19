import VerifiedTalmud.Catalog
/-! 48a:1. Take the proposed reading in which the ox consumes produce brought to the courtyard. Permission makes this the injured party’s domain for the ordinary eating rule. For this theory of liability only, produce placed without permission is compared with produce in the public domain. Other causes of damage are outside the test. -/
namespace Talmud.PermissionAndTheGrazingOx
open Catalog

def words : List String := ["מאי", "ברשות", "ומאי", "שלא", "ברשות", "איכא"]

def context47bp21 : List String := ["ואי", "בעל", "השור"]
def context48ap2 : List String := ["אמרי", "ברשות", "הויא", "לה", "שן", "ברשות", "הניזק", "ושן", "ברשות", "הניזק", "חייבת", "שלא", "ברשות", "הויא", "לה", "שן", "ברה\"ר", "ושן", "ברשות", "הרבים", "פטורה"]
def tooth (permission ordinaryEating : Bool) := permission && ordinaryEating

theorem textualCase (allowed : Bool) :
    ((words.drop 0).take 5 = ["מאי", "ברשות", "ומאי", "שלא", "ברשות"]) ∧
    (((context47bp21.drop 0).take 3 = ["ואי", "בעל", "השור"] ∧ (context48ap2.drop 1).take 6 = ["ברשות", "הויא", "לה", "שן", "ברשות", "הניזק"] ∧ (context48ap2.drop 17).take 4 = ["ושן", "ברשות", "הרבים", "פטורה"]) ∧ (tooth allowed true = allowed)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases allowed <;> decide

theorem consequence (ordinary : Bool) :
    ((words.drop 3).take 3 = ["שלא", "ברשות", "איכא"]) ∧
    (((context47bp21.drop 0).take 3 = ["ואי", "בעל", "השור"] ∧ (context48ap2.drop 1).take 6 = ["ברשות", "הויא", "לה", "שן", "ברשות", "הניזק"] ∧ (context48ap2.drop 17).take 4 = ["ושן", "ברשות", "הרבים", "פטורה"]) ∧ (tooth false ordinary = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases ordinary <;> decide

end Talmud.PermissionAndTheGrazingOx
