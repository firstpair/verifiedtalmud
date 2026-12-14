import VerifiedTalmud.Catalog
/-! 55b:1. He violated a simple commandment; the model checks that a death is accounted for by a sin. They kept the whole Torah and still died, so their deaths are accounted for by sin only if they sinned. -/
namespace Talmud.AngelsAskAboutAdamsDeath
open Catalog

def words : List String := ["מיתיבי", "אמרו", "מלאכי", "השרת", "לפני", "הקב\"ה", "רבונו", "של", "עולם", "מפני", "מה", "קנסת", "מיתה", "על", "אדם", "הראשון", "אמר", "להם", "מצוה", "קלה", "צויתיו", "ועבר", "עליה", "א\"ל", "והלא", "משה", "ואהרן", "שקיימו", "כל", "התורה", "כולה", "ומתו", "א\"ל", "(קהלת", "ט,", "ב)", "מקרה", "אחד", "לצדיק", "ולרשע", "לטוב", "וגו'"]

abbrev deathExplainedBySin (sinned died : Bool) := !died || sinned

def inPassage (p : Person) : Bool :=
  if p = «adam» then decide ((words.drop 14).take 2 = ["אדם", "הראשון"]) else
  if p = «moses» then decide ((words.drop 25).take 1 = ["משה"]) else
  if p = «aaron» then decide ((words.drop 26).take 1 = ["ואהרן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «adam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 18).take 5 = ["מצוה", "קלה", "צויתיו", "ועבר", "עליה"]) ∧
    (deathExplainedBySin true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «adam» = true ∧
     inPassage «moses» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 24).take 8 = ["והלא", "משה", "ואהרן", "שקיימו", "כל", "התורה", "כולה", "ומתו"]) ∧
    (deathExplainedBySin s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AngelsAskAboutAdamsDeath
