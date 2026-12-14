import VerifiedTalmud.Catalog
/-! 129a:9–11. The first flag marks a gift of two fields to two people, the second Rav Dimi’s report that the directive holds only for one person and one field. With one party the reports agree; with two they differ, which the Gemara settles by saying that the amora’im transmit different traditions of Rabbi Yoḥanan. The first flag marks naming each recipient with his field, the second the words “they will inherit”. Reish Lakish requires both. -/
namespace Talmud.TwoPeopleTwoFieldsTraditions
open Catalog

def paragraph9 : List String := ["אלא", "דר'", "יוחנן", "אדרבי", "יוחנן", "קשיא"]
def paragraph10 : List String := ["אמוראי", "נינהו", "ואליבא", "דרבי", "יוחנן"]
def paragraph11 : List String := ["וריש", "לקיש", "אמר", "לא", "קנה", "עד", "שיאמר", "פלוני", "ופלוני", "יירשו", "שדה", "פלונית", "ופלונית", "שנתתים", "להם", "במתנה", "ויירשום"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev effective (twoParties dimiVersion : Bool) := !twoParties || !dimiVersion
abbrev acquires (namesEach saysInherit : Bool) := namesEach && saysInherit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אלא", "דר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 11).take 3 = ["וריש", "לקיש", "אמר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["אלא", "דר'", "יוחנן", "אדרבי", "יוחנן", "קשיא"]) ∧
    (effective false d = true ∧ effective true true = false ∧ effective true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 7 = ["וריש", "לקיש", "אמר", "לא", "קנה", "עד", "שיאמר"]) ∧
    (acquires true false = false ∧ acquires false i = false ∧ acquires true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.TwoPeopleTwoFieldsTraditions
