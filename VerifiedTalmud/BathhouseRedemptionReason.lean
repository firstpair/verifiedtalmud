import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:4:2-4. Ḥalafta ben Shaul permits demai redemption in a bathhouse because no blessing is required. The contrast is with certain produce.
MODEL: Use the blessing obstacle alone and combine the separate setting restrictions on bathhouse and undress. No broader permission follows.
-/
namespace Talmud.BathhouseRedemptionReason
open Catalog

def test (v : Person) (certain bath undressed : Prop) := v=«rebbi-halaphta-b-shal» ∧ (¬certain ∨ ¬bath ∧ ¬undressed)

def attribution4 : List String := ["תַּנָּא", "רִבִּי", "חֲלַפְתָּא", "בֶּן", "שָׁאוּל", "מְחַלְלִין", "דְּמַאי", "בְּמֶרְחַץ", "שֶׁאֵינוֹ", "טָעוּן", "בְּרָכָה.", "הָא", "וַדַּאי", "טָעוּן", "בְּרָכָה.", "רִבִּי", "מָנָא", "בְּעֵי", "קוֹמֵי", "רִבִּי", "יוּדָן", "כֵּיצַד", "הוּא", "מְבָרֵךְ", "אִם", "הָיוּ", "פֵירוֹת", "עַל", "פִּדְיוֹן", "מַעֲשֵׂר", "שֵׁנִי", "אִם", "הָיוּ", "מָעוֹת", "עַל", "חִילּוּל", "מַעֲשֵׂר", "שֵׁנִי."]

def participant (p : Person) : Bool :=
  if p = «mana-demai-first-chapter» then decide ((attribution4.drop 15).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yudan» then decide ((attribution4.drop 19).take 2 = ["רִבִּי", "יוּדָן"]) else
  false

theorem criterion (b u : Prop) :
    (participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-yudan» = true) ∧
    (test «rebbi-halaphta-b-shal» False b u ∧ ¬test «rebbi-halaphta-b-shal» True b u ↔ b ∨ u) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (c u : Prop) :
    (participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-yudan» = true) ∧
    (test «rebbi-halaphta-b-shal» c False u ∧ ¬test «rebbi-halaphta-b-shal» c True u ↔ c ∧ ¬u) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.BathhouseRedemptionReason
