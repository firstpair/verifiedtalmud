import VerifiedTalmud.Catalog
/-! 139b:16–17. The first flag marks a kosher bird, the second that its nest was found; only a kosher bird is called tzippor in Scripture, so a non-kosher nest is exempt. “Tzippor” covers kosher birds (first flag) and “winged” covers non-kosher birds and grasshoppers (second flag); the likeness of anything winged is forbidden whatever the first flag. -/
namespace Talmud.UncleanBirdNotATzippor
open Catalog

def paragraph16 : List String := ["עוף", "טמא", "פטור", "מלשלח:", "מנה\"מ", "א\"ר", "יצחק", "דאמר", "קרא", "כי", "יקרא", "קן", "צפור", "לפניך", "עוף", "משמע", "לן", "בין", "טהור", "בין", "טמא", "צפור", "טהור", "אשכחן", "דאיקרי", "צפור", "טמא", "לא", "אשכחן", "דאיקרי", "צפור"]
def paragraph17 : List String := ["תא", "שמע", "(דברים", "ד,", "יז)", "תבנית", "כל", "צפור", "כנף", "מאי", "לאו", "צפור", "בין", "טהור", "בין", "טמא", "כנף", "חגבים", "לא", "צפור", "טהור", "כנף", "טמא", "וחגבים"]

def words : List String := paragraph16 ++ paragraph17
abbrev mustSendMother (kosherBird nestFound : Bool) := kosherBird && nestFound
abbrev likenessForbidden (tzippor winged : Bool) := tzippor || winged

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 5).take 2 = ["א\"ר", "יצחק"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 21).take 10 = ["צפור", "טהור", "אשכחן", "דאיקרי", "צפור", "טמא", "לא", "אשכחן", "דאיקרי", "צפור"]) ∧
    (mustSendMother false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 50).take 5 = ["צפור", "טהור", "כנף", "טמא", "וחגבים"]) ∧
    (likenessForbidden t true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.UncleanBirdNotATzippor
