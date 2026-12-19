import VerifiedTalmud.Catalog
/-! 67b:1–2. Swarming on earth. The flag says whether it left the produce. -/
namespace Talmud.WormsInLentils
open Catalog

def paragraph1 : List String := ["באביה", "אסורה", "משום", "(ויקרא", "יא,", "מא)", "השרץ", "השורץ", "על", "הארץ"]
def paragraph2 : List String := ["לימא", "מסייע", "ליה", "דתני", "חדא", "על", "הארץ", "להוציא", "את", "הזיזין", "שבעדשים", "ואת", "היתושים", "שבכליסים", "ותולעת", "שבתמרים", "ושבגרוגרות", "ותניא", "אידך", "כל", "השרץ", "השורץ", "על", "הארץ", "לרבות", "תולעת", "שבעיקרי", "זיתים", "ושבעיקרי", "גפנים"]

def words : List String := paragraph1 ++ paragraph2
abbrev permitted4829 (detached : Bool) : Bool := !detached

theorem textualCase  :
    ((words.drop 6).take 4 = ["השרץ", "השורץ", "על", "הארץ"]) ∧
    (permitted4829 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["להוציא", "את", "הזיזין", "שבעדשים"]) ∧
    (permitted4829 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WormsInLentils
