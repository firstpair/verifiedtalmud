import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 69a:2–4. He has seed but cannot father a child, like grain that has not reached a third of its growth; the second flag marks ripe seed. A man “ripens” and fathers, a minor does not; Rav Mordekhai asks Rav Ashi how yazid means ripening and is answered from “Jacob cooked a stew”. The first flag marks seed, the second its ripeness in an adult. -/
namespace Talmud.SeedThatHasNotRipened
open Catalog

def paragraph2 : List String := ["איתיביה", "אביי", "איש", "אין", "לי", "אלא", "איש", "בן", "ט'", "שנים", "ויום", "אחד", "שראוי", "לביאה", "מניין", "ת\"ל", "ואיש"]
def paragraph3 : List String := ["א\"ל", "יש", "לו", "ואינו", "מוליד", "כתבואה", "שלא", "הביאה", "שליש", "דמי"]
def paragraph4 : List String := ["דבי", "חזקיה", "תנא", "(שמות", "כא,", "יד)", "וכי", "יזיד", "איש", "איש", "מזיד", "ומזריע", "ואין", "קטן", "מזיד", "ומזריע", "א\"ל", "רב", "מרדכי", "לרב", "אשי", "מאי", "משמע", "דהאי", "מזיד", "לישנא", "דבשולי", "הוא", "דכתיב", "(בראשית", "כה,", "כט)", "ויזד", "יעקב", "נזיד"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev fathers (hasSeed ripe : Bool) := hasSeed && ripe

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["איתיביה", "אביי"]) else
  if p = «rav-mordekhai» then decide ((words.drop 44).take 3 = ["רב", "מרדכי", "לרב"]) else
  if p = «rav-ashi» then decide ((words.drop 46).take 2 = ["לרב", "אשי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((paragraph4.drop 1).take 1 = ["חזקיה"]) else
  if p = «jacob» then decide ((paragraph4.drop 33).take 1 = ["יעקב"]) else
  false

theorem textualCase (h : Bool) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 18).take 8 = ["יש", "לו", "ואינו", "מוליד", "כתבואה", "שלא", "הביאה", "שליש"]) ∧
    (fathers h false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «jacob» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-mordekhai» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 36).take 7 = ["איש", "מזיד", "ומזריע", "ואין", "קטן", "מזיד", "ומזריע"]) ∧
    (fathers true true = true ∧ fathers h false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SeedThatHasNotRipened
