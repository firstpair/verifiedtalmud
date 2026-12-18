import VerifiedTalmud.Catalog
/-! 51b:1–2. The preceding paragraph at Niddah 51a:20 records agreement with Akiva. Apply both implications to dill before the later challenge concerning spices. Food here means susceptibility to impurity. Keep both implications for two flavorings. Give the first, dill, the corner obligation. The chain alone allows the second to lack susceptibility. -/
namespace Talmud.DillFromPeahToFoodImpurity
open Catalog

def paragraph1 : List String := ["והא", "שבת", "דמיחייב", "בפאה", "ומיחייב", "במעשר", "דתנן", "כל", "שחייב", "בפאה", "חייב", "במעשר"]
def paragraph2 : List String := ["ומדחייב", "במעשר", "מטמא", "טומאת", "אוכלין", "אלמא", "כל", "מילי", "דעביד", "לטעמא", "מטמא", "טומאת", "אוכלין", "דהאי", "שבת", "לטעמא", "עבידא"]

def words : List String := paragraph1 ++ paragraph2
def context51ap20 : List String := ["תנן", "התם", "מודים", "חכמים", "לר'", "עקיבא", "בזורע", "שבת", "או", "חרדל", "בשנים", "ושלשה", "מקומות", "שנותן", "פאה", "מכל", "אחד", "ואחד"]
abbrev chain1893 (corner tithe food : Prop) := (corner → tithe) ∧ (tithe → food)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context51ap20.drop 4).take 2 = ["לר'", "עקיבא"]) else
  false

theorem textualCase (c t f : Prop) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 4 = ["והא", "שבת", "דמיחייב", "בפאה"] ∧
     (words.drop 7).take 5 = ["כל", "שחייב", "בפאה", "חייב", "במעשר"] ∧
     (words.drop 12).take 5 = ["ומדחייב", "במעשר", "מטמא", "טומאת", "אוכלין"]) ∧
    (chain1893 c t f → c → t ∧ f) := by
  refine ⟨by decide, ?_⟩
  intro h hc
  exact ⟨h.1 hc, h.2 (h.1 hc)⟩

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 8 = ["אלמא", "כל", "מילי", "דעביד", "לטעמא", "מטמא", "טומאת", "אוכלין"] ∧
     (words.drop 25).take 4 = ["דהאי", "שבת", "לטעמא", "עבידא"]) ∧
    (∃ c t : Prop, chain1893 True True True ∧ chain1893 c t False ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  exact ⟨False, False, ⟨id,id⟩, ⟨id,id⟩, id⟩

end Talmud.DillFromPeahToFoodImpurity
