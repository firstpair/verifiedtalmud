import VerifiedTalmud.Catalog
/-! 87a:4. The first flag marks a son who deserved burning like Nadav and Abihu, the second that his father’s merit stood for him. Aaron’s merit protected the sons who deserved burning; Nadav and Abihu had no such protection. -/
namespace Talmud.SonsOfAaronSparedByMerit
open Catalog

def words : List String := ["אשריהם", "לצדיקים", "לא", "דיין", "שהן", "זוכין", "אלא", "שמזכין", "לבניהם", "ולבני", "בניהם", "עד", "סוף", "כל", "הדורות", "שכמה", "בנים", "היו", "לו", "לאהרן", "שראויין", "לישרף", "כנדב", "ואביהוא", "שנאמר", "(ויקרא", "י,", "יב)", "הנותרים", "אלא", "שעמד", "להם", "זכות", "אביהם"]

abbrev burned (deserving fatherMerit : Bool) := deserving && !fatherMerit

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 19).take 1 = ["לאהרן"]) else
  if p = «nadav» then decide ((words.drop 22).take 1 = ["כנדב"]) else
  if p = «abihu» then decide ((words.drop 23).take 1 = ["ואביהוא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «aaron» = true ∧
     inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     (words.drop 20).take 4 = ["שראויין", "לישרף", "כנדב", "ואביהוא"]) ∧
    (burned d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «aaron» = true ∧
     inPassage «nadav» = true ∧
     inPassage «abihu» = true ∧
     (words.drop 29).take 5 = ["אלא", "שעמד", "להם", "זכות", "אביהם"]) ∧
    (burned true true = false ∧ burned true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SonsOfAaronSparedByMerit
