import VerifiedTalmud.Catalog
/-! 31b:23. Rabbi Elazar, in the name of Rabbi Yosei ben Zimra, has Hannah list eyes, ears, nose, mouth, hands, legs and breasts, numbered 1 to 7; nothing was created for nothing. Rabbi Elazar is taken as the Amora Rabbi Elazar ben Pedat. The breasts on her heart, organ 7, are for nursing; so she asks for a son to nurse. -/
namespace Talmud.HannahsHeartAndTheOrgans
open Catalog

def words : List String := ["וחנה", "היא", "מדברת", "על", "לבה", "אמר", "רבי", "אלעזר", "משום", "רבי", "יוסי", "בן", "זמרא", "על", "עסקי", "לבה", "אמרה", "לפניו", "רבונו", "של", "עולם", "כל", "מה", "שבראת", "באשה", "לא", "בראת", "דבר", "אחד", "לבטלה", "עינים", "לראות", "ואזנים", "לשמוע", "חוטם", "להריח", "פה", "לדבר", "ידים", "לעשות", "בהם", "מלאכה", "רגלים", "להלך", "בהן", "דדים", "להניק", "בהן", "דדים", "הללו", "שנתת", "על", "לבי", "למה", "לא", "להניק", "בהן", "תן", "לי", "בן", "ואניק", "בהן:"]

abbrev organs : List Nat := [1, 2, 3, 4, 5, 6, 7]
abbrev purposeful (organ : Nat) : Bool := organ ∈ organs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 6).take 2 = ["רבי", "אלעזר"]) else
  if p = «rabbi-yosei-b-zimra» then decide ((words.drop 9).take 4 = ["רבי", "יוסי", "בן", "זמרא"]) else
  if p = «hannah» then decide ((words.drop 0).take 1 = ["וחנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 25).take 5 = ["לא", "בראת", "דבר", "אחד", "לבטלה"]) ∧
    (organs.length = 7 ∧ purposeful 7 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yosei-b-zimra» = true ∧
     inPassage «hannah» = true ∧
     (words.drop 57).take 4 = ["תן", "לי", "בן", "ואניק"]) ∧
    (purposeful 7 = true ∧ purposeful 8 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HannahsHeartAndTheOrgans
