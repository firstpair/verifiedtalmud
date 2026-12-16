import VerifiedTalmud.Catalog
/-! 12b:22. The baraita uses Samson’s words about his eyes for desire and assigns the earlier heart phrase to heresy. The passage about following the Baalim gives the third phrase a distinct reference. -/
namespace Talmud.TheHeartEyesAndStraying
open Catalog

def words : List String := ["דתניא", "אחרי", "לבבכם", "זו", "מינות", "וכן", "הוא", "אומר", "(תהלים", "יד,", "א)", "אמר", "נבל", "בלבו", "אין", "אלהים", "אחרי", "עיניכם", "זה", "הרהור", "עבירה", "שנאמר", "(שופטים", "יד,", "ג)", "ויאמר", "שמשון", "אל", "אביו", "אותה", "קח", "לי", "כי", "היא", "ישרה", "בעיני", "אתם", "זונים", "זה", "הרהור", "ע\"ז", "וכן", "הוא", "אומר", "(שופטים", "ח,", "לג)", "ויזנו", "אחרי", "הבעלים:"]

abbrev gloss337 (word : String) := if word = "heart" then some "heresy" else if word = "eyes" then some "illicit desire" else if word = "straying" then some "idolatry" else none

def inPassage (p : Person) : Bool :=
  if p = «samson» then decide ((words.drop 26).take 1 = ["שמשון"]) else
  false

theorem textualCase  :
    (inPassage «samson» = true ∧
     (words.drop 1).take 4 = ["אחרי", "לבבכם", "זו", "מינות"] ∧
     (words.drop 16).take 5 = ["אחרי", "עיניכם", "זה", "הרהור", "עבירה"] ∧
     (words.drop 25).take 11 = ["ויאמר", "שמשון", "אל", "אביו", "אותה", "קח", "לי", "כי", "היא", "ישרה", "בעיני"]) ∧
    (gloss337 "eyes" = some "illicit desire" ∧ gloss337 "heart" = some "heresy") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «samson» = true ∧
     (words.drop 36).take 5 = ["אתם", "זונים", "זה", "הרהור", "ע\"ז"] ∧
     (words.drop 47).take 3 = ["ויזנו", "אחרי", "הבעלים:"]) ∧
    (gloss337 "straying" = some "idolatry" ∧ gloss337 "straying" ≠ gloss337 "eyes") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheHeartEyesAndStraying
