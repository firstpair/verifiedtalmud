import VerifiedTalmud.Catalog
/-! 13a:6. The aligned edition continues the funeral of Jacob from 13a:5. Record the two classes explicitly included by the teaching without deciding how their mourning appeared. A report about horses alone is compatible with either answer about donkeys. The second inclusion resolves that question. -/
namespace Talmud.BeyondTheHumanMourners
open Catalog

def words : List String := ["(בראשית", "נ,", "י)", "ויספדו", "שם", "מספד", "גדול", "וכבד", "מאד", "תנא", "אפי'", "סוסים", "ואפילו", "חמורים"]

def context13ap5 : List String := ["תנא", "כולם", "למלחמה", "באו", "כיון", "שראו", "כתרו", "של", "יוסף", "תלוי", "בארונו", "של", "יעקב", "נטלו", "כולן", "כתריהן", "ותלאום", "בארונו", "של", "יעקב", "תנא", "שלשים", "וששה", "כתרים", "נתלו", "בארונו", "של", "יעקב"]
abbrev joined1737 (horses donkeys : Bool) := horses && donkeys
def inPassage (p : Person) : Bool :=
  if p = «jacob» then decide ((context13ap5.drop 10).take 3 = ["בארונו", "של", "יעקב"]) else
  false

theorem textualCase (h d : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 3).take 6 = ["ויספדו", "שם", "מספד", "גדול", "וכבד", "מאד"] ∧
     (words.drop 10).take 4 = ["אפי'", "סוסים", "ואפילו", "חמורים"]) ∧
    (joined1737 h d = true ↔ h = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «jacob» = true ∧
     (words.drop 10).take 4 = ["אפי'", "סוסים", "ואפילו", "חמורים"]) ∧
    (joined1737 true d ≠ joined1737 true false ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.BeyondTheHumanMourners
