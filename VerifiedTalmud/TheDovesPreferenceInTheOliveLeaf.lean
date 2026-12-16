import VerifiedTalmud.Catalog
/-! 18b:15. The preferred clause joins bitterness to divine provision. The rejected clause pairs sweetness with dependence on human beings. The exposition repeats the Genesis word before adducing the related verb in the final request for bread from Proverbs. -/
namespace Talmud.TheDovesPreferenceInTheOliveLeaf
open Catalog

def words : List String := ["וא\"ר", "ירמיה", "בן", "אלעזר", "מאי", "דכתיב", "(בראשית", "ח,", "יא)", "והנה", "עלה", "זית", "טרף", "בפיה", "אמרה", "יונה", "לפני", "הקב\"ה", "רבש\"ע", "יהיו", "מזונותי", "מרורין", "כזית", "ומסורין", "בידך", "ואל", "יהיו", "מתוקין", "כדבש", "ותלוין", "ביד", "בשר", "ודם", "כתיב", "הכא", "טרף", "וכתיב", "התם", "(משלי", "ל,", "ח)", "הטריפני", "לחם", "חוקי"]

abbrev preferred166 := (words.drop 21).take 4
abbrev avoided166 := (words.drop 27).take 6

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jeremiah-b-eleazar» then decide ((words.drop 1).take 3 = ["ירמיה", "בן", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 19).take 6 = ["יהיו", "מזונותי", "מרורין", "כזית", "ומסורין", "בידך"] ∧
     (words.drop 25).take 8 = ["ואל", "יהיו", "מתוקין", "כדבש", "ותלוין", "ביד", "בשר", "ודם"]) ∧
    (preferred166 = ["מרורין","כזית","ומסורין","בידך"] ∧ avoided166 = ["מתוקין","כדבש","ותלוין","ביד","בשר","ודם"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-jeremiah-b-eleazar» = true ∧
     (words.drop 9).take 5 = ["והנה", "עלה", "זית", "טרף", "בפיה"] ∧
     (words.drop 33).take 5 = ["כתיב", "הכא", "טרף", "וכתיב", "התם"] ∧
     (words.drop 41).take 3 = ["הטריפני", "לחם", "חוקי"]) ∧
    ((words.filter (· == "טרף")).length = 2 ∧ words.drop (words.length - 3) = ["הטריפני","לחם","חוקי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheDovesPreferenceInTheOliveLeaf
