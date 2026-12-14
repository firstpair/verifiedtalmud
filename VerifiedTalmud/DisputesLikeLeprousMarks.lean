import VerifiedTalmud.Catalog
/-! 50a:1–3. The first flag marks daytime, the second a blind judge. Like leprous marks, disputes are judged by day and not by a blind judge. “He shall be brought to Aaron the priest or to one of his sons” teaches that a single priest examines leprous marks; disputes are judged by three. -/
namespace Talmud.DisputesLikeLeprousMarks
open Catalog

def paragraph1 : List String := ["רבי", "מאיר", "היא", "דתניא", "היה", "רבי", "מאיר", "אומר", "מה", "ת\"ל", "(דברים", "כא,", "ה)", "על", "פיהם", "יהיה", "כל", "ריב", "וכל", "נגע", "וכי", "מה", "ענין", "ריבים", "אצל", "נגעים", "מקיש", "ריבים", "לנגעים", "מה", "נגעים", "ביום", "דכתיב", "(ויקרא", "יג,", "יד)", "וביום", "הראות", "בו", "אף", "ריבים", "ביום"]
def paragraph2 : List String := ["ומה", "נגעים", "שלא", "בסומא", "דכתיב", "(ויקרא", "יג,", "יב)", "לכל", "מראה", "עיני", "הכהן", "אף", "ריבים", "שלא", "בסומא", "ומקיש", "נגעים", "לריבים", "מה", "ריבים", "שלא", "בקרובים", "אף", "נגעים", "שלא", "בקרובים"]
def paragraph3 : List String := ["אי", "מה", "ריבים", "בשלשה", "אף", "נגעים", "בשלשה", "ודין", "הוא", "ממונו", "בשלשה", "גופו", "לא", "כ\"ש", "ת\"ל", "(ויקרא", "יג,", "ב)", "והובא", "אל", "אהרן", "הכהן", "או", "אל", "אחד", "מבניו", "הכהנים", "הא", "למדת", "שאפילו", "כהן", "אחד", "רואה", "את", "הנגעים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev validSession (daytime blind : Bool) := daytime && !blind
abbrev examiners (dispute : Bool) : Nat := if dispute then 3 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 4 = ["היה", "רבי", "מאיר", "אומר"]) else
  if p = «aaron» then decide ((words.drop 88).take 3 = ["אל", "אהרן", "הכהן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 54).take 4 = ["אף", "ריבים", "שלא", "בסומא"]) ∧
    (validSession d true = false ∧ validSession true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 96).take 8 = ["הא", "למדת", "שאפילו", "כהן", "אחד", "רואה", "את", "הנגעים"]) ∧
    (examiners false = 1 ∧ examiners true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputesLikeLeprousMarks
