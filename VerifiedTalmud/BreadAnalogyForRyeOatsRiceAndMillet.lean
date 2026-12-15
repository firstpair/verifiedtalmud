import VerifiedTalmud.Catalog
/-! 70b:1–2. Restrict the universe to these four examples and assume all other dough conditions. Reish Lakish transfers the matza grain criterion. Contrast rye and oats with the two exclusions. -/
namespace Talmud.BreadAnalogyForRyeOatsRiceAndMillet
open Catalog

def paragraph1 : List String := ["גולבא", "שיפון", "דישרא", "שיבולת", "שועל", "שבולי", "תעלא", "הני", "אין", "אורז", "ודוחן", "לא"]
def paragraph2 : List String := ["מנא", "הני", "מילי", "אמר", "ריש", "לקיש", "אתיא", "לחם", "לחם", "ממצה", "כתיב", "הכא", "(במדבר", "טו,", "יט)", "והיה", "באכלכם", "מלחם", "הארץ", "וכתיב", "התם", "(דברים", "טז,", "ג)", "לחם", "עוני"]

def words : List String := paragraph1 ++ paragraph2
abbrev teacher := «rabbi-shimon-b-lakish»
inductive Grain where | rye | oats | rice | millet deriving DecidableEq
abbrev matza := [Grain.rye,.oats]
abbrev obligated (g : Grain) := g ∈ matza

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["ריש", "לקיש"]) else
  false

theorem textualCase (g : Grain) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 1).take 6 = ["שיפון", "דישרא", "שיבולת", "שועל", "שבולי", "תעלא"] ∧
     (words.drop 7).take 5 = ["הני", "אין", "אורז", "ודוחן", "לא"]) ∧
    (¬ obligated g ↔ g = .rice ∨ g = .millet) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 15).take 7 = ["אמר", "ריש", "לקיש", "אתיא", "לחם", "לחם", "ממצה"] ∧
     (words.drop 29).take 2 = ["מלחם", "הארץ"] ∧
     (words.drop 36).take 2 = ["לחם", "עוני"]) ∧
    (teacher = «rabbi-shimon-b-lakish» ∧ obligated .rye ∧ obligated .oats ∧ ¬ obligated .rice ∧ ¬ obligated .millet) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BreadAnalogyForRyeOatsRiceAndMillet
