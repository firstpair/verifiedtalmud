import VerifiedTalmud.Catalog
/-! 1:9:3. TEXT Keep the question about spiced wine distinct from the later limit of the dispute over preparation. -/
namespace Talmud.FestivalGrinding
open Catalog

def wine : List String := ["יִצְחָק", "דִּיהָבָא", "שְׁאַל", "לְרִבִּי", "יוֹחָנָן.", "מָהוּ", "מִישְׁחוֹק", "קוֹנְדִּיטוֹן", "בְּיוֹמָא", "טָבָא.", "אֲמַר", "לֵיהּ.", "שְׁרֵי.", "וְיַיב", "לִי", "וַאֲנָא", "שָׁתִי."]
def cooking : List String := ["רִבִּי", "יִצְחָק", "בֵּירִבִּי", "לָעְזָר", "בְשֵׁם", "רִבִּי", "אִימִּי", "אָבוֹי", "דְרִבִּי", "אֶבְדוֹמָא", "דִצִיפּוֹרִין.", "מַה", "פְלִיגִין.", "לִיתֵּן", "לַצְּלִי.", "הָא", "לִקְדֵירָה", "מוּתָּר."]

def exchange (asker teacher : Person) (i : Nat) :=
  asker = «isaac-gold» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ wine[i]? = some "שְׁרֵי."

theorem answer : exchange «isaac-gold» «rabbi-yochanan-b-napacha» 12 ∧ wine[7]? = some "קוֹנְדִּיטוֹן" := by
  unfold exchange
  decide

inductive Use where | wine | pot | roast deriving DecidableEq
abbrev clearPermission (p : Person) (u : Use) :=
  (p = «rabbi-yochanan-b-napacha» ∧ u = .wine) ∨ (p = «rebbi-immi-the-father-of-rebbi-eudaimon-of-sepphoris» ∧ u = .pot)

theorem residual (u : Use) :
    (¬ clearPermission «rabbi-yochanan-b-napacha» u ∧ ¬ clearPermission «rebbi-immi-the-father-of-rebbi-eudaimon-of-sepphoris» u) ↔ u = .roast := by
  cases u <;> decide

theorem separate (u : Use) (p : Person) (h : clearPermission p u) :
    (p = «rebbi-immi-the-father-of-rebbi-eudaimon-of-sepphoris» ↔ u = .pot) ∧ (p = «rabbi-yochanan-b-napacha» ↔ u = .wine) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Talmud.FestivalGrinding
