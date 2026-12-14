import VerifiedTalmud.Catalog
/-! 96b:7–8. Rabbi Yosei and Rabbi Shimon: women may lean optionally; the anonymous view (Rabbi Yehuda) excludes daughters of Israel. ר"ש in this baraita is taken as Rabbi Shimon bar Yoḥai. The unattributed Sifra follows Rabbi Yehuda. -/
namespace Talmud.DaughtersOfIsraelAndLeaning
open Catalog

def paragraph7 : List String := ["ולא", "ר'", "יהודה", "סבר", "לה", "כר'", "יוסי", "דתניא", "(ויקרא", "א,", "ב)", "דבר", "אל", "בני", "ישראל", "וסמך", "בני", "ישראל", "סומכין", "ואין", "בנות", "ישראל", "סומכות", "רבי", "יוסי", "ור\"ש", "אומרים", "נשים", "סומכות", "רשות"]
def paragraph8 : List String := ["וסתם", "סיפרא", "מני", "ר'", "יהודה"]

def words : List String := paragraph7 ++ paragraph8
abbrev mayLean (p : Person) : Bool := if p = «rabbi-yose-b-chalafta» then true else if p = «shimon-bar-yochai» then true else false
abbrev sifraAuthor (p : Person) : Bool := decide (p = «rabbi-yehudah-b-ilai»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["ולא", "ר'", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 23).take 3 = ["רבי", "יוסי", "ור\"ש"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 25).take 2 = ["ור\"ש", "אומרים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 16).take 14 = ["בני", "ישראל", "סומכין", "ואין", "בנות", "ישראל", "סומכות", "רבי", "יוסי", "ור\"ש", "אומרים", "נשים", "סומכות", "רשות"]) ∧
    (mayLean «rabbi-yose-b-chalafta» = true ∧ mayLean «shimon-bar-yochai» = true ∧ mayLean «rabbi-yehudah-b-ilai» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 5 = ["וסתם", "סיפרא", "מני", "ר'", "יהודה"]) ∧
    (sifraAuthor «rabbi-yehudah-b-ilai» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DaughtersOfIsraelAndLeaning
