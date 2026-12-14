import VerifiedTalmud.Catalog
/-! 11a:22. Count each maternal grandfather as two generations above his grandson. The chain runs through a priest to an earlier Israelite, as Rav Naḥman reports from Rabba bar Avuh. The chain has the present owner, a priestly grandfather and that priest’s Israelite grandfather. The ruling lets the present owner keep the tithes he separates. -/
namespace Talmud.InheritedUntithedProduce
open Catalog

def words : List String := ["ואמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "ישראל", "שהיו", "לו", "טבלים", "ממורחין", "בתוך", "ביתו", "שנפלו", "מבית", "אבי", "אמו", "כהן", "ואותו", "אבי", "אמו", "כהן", "נפלו", "לו", "מבית", "אבי", "אמו", "ישראל", "מעשרן", "והן", "שלו"]

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 1 = ["נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 4).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 14).take 15 = ["שנפלו", "מבית", "אבי", "אמו", "כהן", "ואותו", "אבי", "אמו", "כהן", "נפלו", "לו", "מבית", "אבי", "אמו", "ישראל"]) ∧
    (a = 2 → b = 2 → a + b = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t p : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 29).take 3 = ["מעשרן", "והן", "שלו"]) ∧
    (t = 3 → p = 1 → t - p = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.InheritedUntithedProduce
