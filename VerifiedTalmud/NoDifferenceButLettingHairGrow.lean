import VerifiedTalmud.Catalog
/-! 15b:7–9. Only in letting the hair grow and rending the garments: two differences. Rabbi Yose ben Zimra’s statement that slander brings leprosy precedes it. He reads metzora as motzi shem ra, one who defames: the law of the leper is the law of the slanderer. -/
namespace Talmud.NoDifferenceButLettingHairGrow
open Catalog

def paragraph7 : List String := ["ואמר", "ר'", "יוסי", "בן", "זימרא", "כל", "המספר", "לשון", "הרע", "נגעים", "באים", "עליו", "שנאמר", "(תהלים", "קא,", "ה)", "מלשני", "בסתר", "רעהו", "אותו", "אצמית", "וכתיב", "התם", "{ויקרא", "כה", "}", "לצמיתות", "ומתרגמינן", "לחלוטין"]
def paragraph8 : List String := ["ותנן", "אין", "בין", "מצורע", "מוסגר", "למצורע", "מוחלט", "אלא", "פריעה", "ופרימה"]
def paragraph9 : List String := ["אמר", "ריש", "לקיש", "מאי", "דכתיב", "(ויקרא", "יד,", "ב)", "זאת", "תהיה", "תורת", "המצורע", "זאת", "תהיה", "תורתו", "של", "מוציא", "שם", "רע"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev differences : List String := ["letting the hair grow", "rending the garments"]
abbrev lawOf (word : String) : String := if word = "metzora" then "motzi shem ra" else word

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-zemina» then decide ((words.drop 1).take 4 = ["ר'", "יוסי", "בן", "זימרא"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 39).take 4 = ["אמר", "ריש", "לקיש", "מאי"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-yose-b-zemina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 36).take 3 = ["אלא", "פריעה", "ופרימה"]) ∧
    (differences.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-yose-b-zemina» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 51).take 7 = ["זאת", "תהיה", "תורתו", "של", "מוציא", "שם", "רע"]) ∧
    (lawOf "metzora" = "motzi shem ra") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoDifferenceButLettingHairGrow
