import VerifiedTalmud.Catalog
/-! 92b:7–8. The first flag marks that Rabbi Yehuda answered the Rabbis’ argument, the second that they answered his. Rabbi Yehuda says neither side found an answer to the other. The first flag marks that he intended to carry it behind him, the second that it ended up behind him. If he intended behind him and it came behind him, all agree he is liable; behind his hand or foot all agree he is exempt; they dispute his money-belt. -/
namespace Talmud.NeitherSideFoundAnAnswer
open Catalog

def paragraph7 : List String := ["אמר", "ר'", "יהודה", "אני", "אמרתי", "דבר", "אחד", "והן", "אמרו", "דבר", "אחד", "אני", "לא", "מצאתי", "תשובה", "לדבריהם", "והן", "לא", "מצאו", "תשובה", "לדברי", "מדקאמר", "להו", "אי", "אתם", "מודין", "לאו", "מכלל", "דפטרי", "רבנן", "וליטעמיך", "דקאמרי", "ליה", "אי", "אתה", "מודה", "מכלל", "דמחייב", "רבי", "יהודה", "והתניא", "לאחר", "ידו", "ורגלו", "ד\"ה", "פטור"]
def paragraph8 : List String := ["אלא", "לאחריו", "ובא", "לו", "לאחריו", "ד\"ה", "חייב", "לאחר", "ידו", "ורגלו", "דברי", "הכל", "פטור", "כי", "פליגי", "בפונדתו", "ופיה", "למטה", "מר", "מדמי", "ליה", "לאחריו", "ובא", "לו", "לאחריו", "ומר", "מדמי", "ליה", "לאחר", "ידו", "ורגלו:"]

def words : List String := paragraph7 ++ paragraph8
abbrev stalemate (yehudaAnswered rabbisAnswered : Bool) := !yehudaAnswered && !rabbisAnswered
abbrev liableCarry (intendedBehind arrivedBehind : Bool) := intendedBehind && arrivedBehind

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "יהודה"]) else
  false

theorem textualCase (r y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 5 = ["אני", "לא", "מצאתי", "תשובה", "לדבריהם"]) ∧
    (stalemate false false = true ∧ stalemate true r = false ∧ stalemate y true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases y <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 41).take 3 = ["לאחר", "ידו", "ורגלו"]) ∧
    (liableCarry true true = true ∧ liableCarry true false = false ∧ liableCarry false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.NeitherSideFoundAnAnswer
