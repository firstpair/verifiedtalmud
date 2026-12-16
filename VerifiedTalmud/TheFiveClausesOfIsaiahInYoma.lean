import VerifiedTalmud.Catalog
/-! 9b:6. Concatenate their opening phrases without the intervening explanations. They reproduce exactly the first ten words of the cited description. The final pair of headings, ending just before Rabbi Yitzḥak’s explanation, restores the whole fifteen-word sequence in order. -/
namespace Talmud.TheFiveClausesOfIsaiahInYoma
open Catalog

def words : List String := ["גלוי", "עריות", "דכתיב", "(ישעיהו", "ג,", "טז)", "ויאמר", "ה'", "יען", "כי", "גבהו", "בנות", "ציון", "ותלכנה", "נטויות", "גרון", "ומשקרות", "עינים", "הלוך", "וטפוף", "תלכנה", "וברגליהן", "תעכסנה", "יען", "כי", "גבהו", "בנות", "ציון", "שהיו", "מהלכות", "ארוכה", "בצד", "קצרה", "ותלכנה", "נטויות", "גרון", "שהיו", "מהלכות", "בקומה", "זקופה", "ומשקרות", "עינים", "דהוו", "מליין", "כוחלא", "עיניהן", "הלוך", "וטפוף", "תלכנה", "שהיו", "מהלכות", "עקב", "בצד", "גודל", "וברגליהן", "תעכסנה", "א\"ר", "יצחק", "שהיו", "מביאות", "מור", "ואפרסמון", "ומניחות", "במנעליהן", "וכשמגיעות", "אצל", "בחורי", "ישראל", "בועטות", "ומתיזות", "עליהן", "ומכניסין", "בהן", "יצה\"ר", "כארס", "בכעוס"]

abbrev citation331 := (words.drop 8).take 15
abbrev opening331 := (words.drop 23).take 5 ++ (words.drop 33).take 3 ++ (words.drop 40).take 2
abbrev closing331 := (words.drop 46).take 3 ++ (words.drop 54).take 2

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 3).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-yitzhak» then decide ((words.drop 57).take 1 = ["יצחק"]) else
  false

theorem textualCase  :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 8).take 5 = ["יען", "כי", "גבהו", "בנות", "ציון"] ∧
     (words.drop 13).take 3 = ["ותלכנה", "נטויות", "גרון"] ∧
     (words.drop 16).take 2 = ["ומשקרות", "עינים"]) ∧
    (opening331 = citation331.take 10) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 46).take 3 = ["הלוך", "וטפוף", "תלכנה"] ∧
     (words.drop 54).take 2 = ["וברגליהן", "תעכסנה"] ∧
     (words.drop 56).take 2 = ["א\"ר", "יצחק"]) ∧
    (opening331 ++ closing331 = citation331 ∧ closing331.length = 5) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheFiveClausesOfIsaiahInYoma
