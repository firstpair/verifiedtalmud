import VerifiedTalmud.Catalog
/-! 53a:21–22. Rabbi Shmuel bar Naḥmani cites Rabbi Yonatan, taken here as Rabbi Yonatan ben Elazar, his teacher. On arrival one faces the high place. The first flag records arrival, the second that the departure is compared to the arrival. Only through the comparison does one leave facing the shrine. -/
namespace Talmud.LeavingTheHolyPlaceFacingIt
open Catalog

def paragraph21 : List String := ["יצא", "ובא", "לו", "דרך", "כניסתו", "מנא", "הני", "מילי", "א\"ר", "שמואל", "בר", "נחמני", "א\"ר", "יונתן", "אמר", "קרא", "(דברי", "הימים", "ב", "א,", "יג)", "ויבא", "שלמה", "לבמה", "אשר", "בגבעון", "ירושלם", "וכי", "מה", "ענין", "גבעון", "אצל", "ירושלים"]
def paragraph22 : List String := ["אלא", "מקיש", "יציאתו", "מגבעון", "לירושלים", "לביאתו", "מירושלים", "לגבעון", "מה", "ביאתו", "מירושלים", "לגבעון", "פניו", "כלפי", "במה", "כדרך", "ביאתו", "אף", "יציאתו", "מגבעון", "לירושלים", "פניו", "כלפי", "במה", "כדרך", "ביאתו"]

def words : List String := paragraph21 ++ paragraph22
abbrev facesShrine (arriving compared : Bool) := arriving || compared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 9).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yonatan-b-elazar» then decide ((words.drop 13).take 3 = ["יונתן", "אמר", "קרא"]) else
  if p = «king-solomon» then decide ((words.drop 22).take 2 = ["שלמה", "לבמה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 27).take 6 = ["וכי", "מה", "ענין", "גבעון", "אצל", "ירושלים"]) ∧
    (facesShrine true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yonatan-b-elazar» = true ∧
     inPassage «king-solomon» = true ∧
     (words.drop 34).take 5 = ["מקיש", "יציאתו", "מגבעון", "לירושלים", "לביאתו"]) ∧
    (facesShrine false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LeavingTheHolyPlaceFacingIt
