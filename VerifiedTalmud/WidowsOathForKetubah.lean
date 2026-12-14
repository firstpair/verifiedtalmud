import VerifiedTalmud.Catalog
/-! 88a:11. Rabbi Yirmeya attaches Rabbi Shimon’s words to this clause. On the first view she swears whether she claims maintenance or her marriage contract. The first flag selects Rabbi Shimon’s view, on which the oath depends on her claiming the marriage contract. -/
namespace Talmud.WidowsOathForKetubah
open Catalog

def words : List String := ["ר\"ש", "אומר", "כל", "זמן", "שתובעת", "כתובתה", "וכו':", "ר\"ש", "אהייא", "אמר", "ר'", "ירמיה", "אהא", "ונפרעת", "שלא", "בפניו", "לא", "תפרע", "אלא", "בשבועה", "לא", "שנא", "למזוני", "ולא", "שנא", "לכתובה", "ואתא", "ר'", "שמעון", "למימר", "כל", "זמן", "שתובעת", "כתובתה", "יורשיה", "משביעין", "אותה"]

abbrev oathImposed (shimonView claimsKetubah : Bool) := !shimonView || claimsKetubah

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 2 = ["ירמיה", "אהא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 28).take 2 = ["שמעון", "למימר"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 6 = ["לא", "שנא", "למזוני", "ולא", "שנא", "לכתובה"]) ∧
    (oathImposed false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 7 = ["כל", "זמן", "שתובעת", "כתובתה", "יורשיה", "משביעין", "אותה"]) ∧
    (oathImposed true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.WidowsOathForKetubah
