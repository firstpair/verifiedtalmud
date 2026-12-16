import VerifiedTalmud.Catalog
/-! 120b:18–21. Rabbi Yehoshua’s local interpretation limits the first field to oil from olives or wine from grapes. Other requirements are fixed. The second field tracks the corresponding liquid restriction for orla liability. The two rules share a species boundary, though their legal effects differ. -/
namespace Talmud.LiquidsFromFirstFruitsAndOrla
open Catalog

def paragraph18 : List String := ["והא", "דתנן", "אין", "מביאין", "בכורים", "משקה", "אלא", "היוצא", "מן", "הזיתים", "ומן", "הענבים", "מני"]
def paragraph19 : List String := ["רבי", "יהושע", "היא", "דאמר", "דון", "מינה", "ואוקי", "באתרה", "וגמר", "להו", "לבכורים", "מתרומה"]
def paragraph20 : List String := ["והא", "דתנן", "אין", "סופגין", "את", "הארבעים", "משום", "ערלה", "אלא", "על", "היוצא", "מן", "הזיתים", "ומן", "הענבים", "מני"]
def paragraph21 : List String := ["רבי", "יהושע", "היא", "דאמר", "דון", "מינה", "ואוקי", "באתרה", "וגמר", "להו", "לבכורים", "מתרומה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20 ++ paragraph21
abbrev liquids314 (olive grape : Bool) := (olive || grape, olive || grape)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 13).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (o g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 2).take 10 = ["אין", "מביאין", "בכורים", "משקה", "אלא", "היוצא", "מן", "הזיתים", "ומן", "הענבים"] ∧
     (words.drop 13).take 8 = ["רבי", "יהושע", "היא", "דאמר", "דון", "מינה", "ואוקי", "באתרה"]) ∧
    ((liquids314 o g).1 = true ↔ o = true ∨ g = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases g <;> decide

theorem consequence (o g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 27).take 13 = ["אין", "סופגין", "את", "הארבעים", "משום", "ערלה", "אלא", "על", "היוצא", "מן", "הזיתים", "ומן", "הענבים"] ∧
     (words.drop 41).take 8 = ["רבי", "יהושע", "היא", "דאמר", "דון", "מינה", "ואוקי", "באתרה"]) ∧
    ((liquids314 o g).1 = (liquids314 o g).2) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases g <;> decide

end Talmud.LiquidsFromFirstFruitsAndOrla
