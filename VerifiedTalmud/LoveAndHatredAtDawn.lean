import VerifiedTalmud.Catalog
/-! 105b:11. True denotes love and false hatred. Each example is a person of rank who saddled his own animal early in the morning. The teaching in the name of Rabbi Shimon ben Elazar sets Balaam against Abraham. -/
namespace Talmud.LoveAndHatredAtDawn
open Catalog

def words : List String := ["(במדבר", "כב,", "כא)", "ויקם", "בלעם", "בבקר", "ויחבוש", "את", "אתונו", "תנא", "משום", "רבי", "שמעון", "בן", "אלעזר", "אהבה", "מבטלת", "שורה", "של", "גדולה", "מאברהם", "דכתיב", "(בראשית", "כא,", "יד)", "וישכם", "אברהם", "בבקר", "שנאה", "מבטלת", "שורה", "של", "גדולה", "מבלעם", "שנאמר", "ויקם", "בלעם", "בבקר", "ויחבוש", "את", "אתונו"]

abbrev motive (p : Person) : Option Bool := if p = «abraham» then some true else if p = «balaam» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 12).take 3 = ["שמעון", "בן", "אלעזר"]) else
  if p = «abraham» then decide ((words.drop 20).take 1 = ["מאברהם"]) else
  if p = «balaam» then decide ((words.drop 33).take 1 = ["מבלעם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abraham» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 15).take 6 = ["אהבה", "מבטלת", "שורה", "של", "גדולה", "מאברהם"]) ∧
    (motive «abraham» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-elazar» = true ∧
     inPassage «abraham» = true ∧
     inPassage «balaam» = true ∧
     (words.drop 28).take 6 = ["שנאה", "מבטלת", "שורה", "של", "גדולה", "מבלעם"]) ∧
    (motive «balaam» = some false ∧ motive «abraham» ≠ motive «balaam») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LoveAndHatredAtDawn
