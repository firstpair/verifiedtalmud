import VerifiedTalmud.Catalog
/-! 4b:2–4. Silver serves in both periods. Combining that precedent with the later use of a lamb supplies the proposed analogy for the wilderness period. Model the inference as binding only absent a distinguishing use. Redemption of consecrated property and second tithe distinguishes silver and leaves both answers open on this argument alone. -/
namespace Talmud.SilverAndTheLambAcrossGenerations
open Catalog

def paragraph2 : List String := ["וממאי", "דבשה", "אמר", "רב", "חסדא", "נאמר", "כסף", "לדורות", "ונאמר", "שה", "לדורות"]
def paragraph3 : List String := ["מה", "כסף", "האמור", "לדורות", "בו", "פדו", "לדורות", "בו", "פדו", "לאותה", "שעה", "אף", "שה", "האמור", "לדורות", "בו", "פדו", "לדורות", "בו", "פדו", "באותה", "שעה"]
def paragraph4 : List String := ["מה", "לכסף", "שכן", "פודין", "בו", "הקדשות", "ומעשר", "שני"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev analogy117 (silverThen silverLater lambLater : Bool) := silverThen && silverLater && lambLater
abbrev compatible117 (extraUses lambThen : Bool) := extraUses || lambThen

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 3).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 2).take 9 = ["אמר", "רב", "חסדא", "נאמר", "כסף", "לדורות", "ונאמר", "שה", "לדורות"] ∧
     (words.drop 22).take 11 = ["אף", "שה", "האמור", "לדורות", "בו", "פדו", "לדורות", "בו", "פדו", "באותה", "שעה"]) ∧
    (analogy117 true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 33).take 8 = ["מה", "לכסף", "שכן", "פודין", "בו", "הקדשות", "ומעשר", "שני"]) ∧
    (compatible117 true b = true ∧ compatible117 false b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SilverAndTheLambAcrossGenerations
