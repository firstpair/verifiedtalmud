import VerifiedTalmud.Catalog
/-! 18a:17. Rabbi Elazar reads “and He called him El, God of Israel” as God calling Jacob El. Rabbi Aḥa, who transmits it, is left unnamed because the catalog entry for Rav Aḥa mixes the Talmuds. The first flag says the verse speaks of the altar, the second that its subject is written as “Jacob”; were it the altar, the verse would need “and Jacob called it”. -/
namespace Talmud.GodCalledJacobEl
open Catalog

def words : List String := ["וא\"ר", "אחא", "א\"ר", "אלעזר", "מנין", "שקראו", "הקב\"ה", "ליעקב", "אל", "שנאמר", "(בראשית", "לג,", "כ)", "ויקרא", "לו", "אל", "אלהי", "ישראל", "דאי", "סלקא", "דעתך", "למזבח", "קרא", "ליה", "יעקב", "אל", "ויקרא", "לו", "יעקב", "מיבעי", "ליה", "אלא", "ויקרא", "לו", "ליעקב", "אל", "ומי", "קראו", "אל", "אלהי", "ישראל"]

abbrev calledEl (p : Person) : Bool := decide (p = «jacob»)
abbrev readingFits (altar namedJacob : Bool) : Bool := !altar || namedJacob

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 3).take 1 = ["אלעזר"]) else
  if p = «jacob» then decide ((words.drop 24).take 1 = ["יעקב"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 32).take 4 = ["ויקרא", "לו", "ליעקב", "אל"]) ∧
    (calledEl «jacob» = true ∧ calledEl «rabbi-elazar-b-pedat» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «jacob» = true ∧
     (words.drop 26).take 5 = ["ויקרא", "לו", "יעקב", "מיבעי", "ליה"]) ∧
    (readingFits a b = true ↔ (a = false ∨ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.GodCalledJacobEl
