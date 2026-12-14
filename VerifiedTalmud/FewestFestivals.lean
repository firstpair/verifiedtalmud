import VerifiedTalmud.Catalog
/-! 4b:8–9. The least that a plural denotes is two. Rabbi Yona compares all the festivals to one another. Take one atonement for each of three pilgrimage festivals as an illustration. -/
namespace Talmud.FewestFestivals
open Catalog

def paragraph8 : List String := ["ורבי", "אליעזר", "בן", "יעקב", "מאי", "טעמא", "דכתיב", "(במדבר", "כט,", "לט)", "אלה", "תעשו", "לה'", "במועדיכם", "מיעוט", "מועדים", "שנים"]
def paragraph9 : List String := ["ורבנן", "ההוא", "לכדרבי", "יונה", "דאמר", "רבי", "יונה", "הוקשו", "כל", "המועדים", "כולם", "זה", "לזה", "שכולן", "מכפרים", "על", "טומאת", "מקדש", "וקדשיו"]

def words : List String := paragraph8 ++ paragraph9


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 20).take 1 = ["יונה"]) else
  false

theorem textualCase (m : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 14).take 3 = ["מיעוט", "מועדים", "שנים"]) ∧
    (m = 1 → m < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e : Nat) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 24).take 6 = ["הוקשו", "כל", "המועדים", "כולם", "זה", "לזה"]) ∧
    (e = 1 → 3 * e = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FewestFestivals
