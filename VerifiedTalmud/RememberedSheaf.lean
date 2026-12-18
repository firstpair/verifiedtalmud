import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:6:2. The memory condition only. Keep the field workers and owner separate from passersby. -/
namespace Talmud.RememberedSheaf
open Catalog

def closing : List String := ["עַד", "שֶׁיִּשְׁכְּחוּהוּ", "כָּל", "אָדָם."]

def forgotten (t : Option Person) (owner workers : Prop) (remember : Nat → Prop) :=
  ¬ owner ∧ ¬ workers ∧ (t = some «rabbi-shimon-b-yehudah» → ∀ i, ¬ remember i)

def attribution2 : List String := ["הלכה:", "הָעוֹמֶר", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִין", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "אֵינוֹ", "שִׁכְחָה", "דִּכְתִיב", "קְצִירְךָ", "וְשָׁכַחְתָּ.", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "וְלֹא", "שְׁכָחוּהוּ", "פוֹעֲלִים", "אֵינוֹ", "שִׁכְחָה", "דִּכְתִיב", "כִּי", "תִקְצוֹר", "וְשָׁכַחְתָּ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה", "אוֹמֵר", "מִשֵּׁם", "רִבִּי", "שִׁמְעוֹן", "אֲפִילוּ", "חַמָּרִין", "שֶׁהֵן", "עוֹבְרִין", "בַּדֶּרֶךְ", "וְרָאוּ", "עוֹמֶר", "אֶחָד", "שֶׁשְּׁכָחוּהוּ", "פוֹעֲלִים", "וְלֹא", "שְׁכָחוֹ", "בַּעַל", "הַבַּיִת", "אֵינוֹ", "שִׁכְחָה", "עַד", "שֶׁיִּשְׁכְּחוּהוּ", "כָּל", "אָדָם."]

def participant (p : Person) : Bool :=
  if p = «rabbi-shimon-b-yehudah» then decide ((attribution2.drop 25).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יְהוּדָה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution2.drop 30).take 3 = ["מִשֵּׁם", "רִבִּי", "שִׁמְעוֹן"]) else
  false

theorem distinction (o w : Prop) (r : Nat → Prop) :
    (participant «shimon-bar-yochai» = true) ∧
    (forgotten none o w r ∧ ¬ forgotten (some «rabbi-shimon-b-yehudah») o w r ↔ ¬ o ∧ ¬ w ∧ ∃ i, r i) := by
  refine ⟨by decide, ?_⟩
  simp [forgotten]
  grind

theorem oneDriver (o w : Prop) (r : Nat → Prop) (i : Nat) (h : r i) :
    (participant «shimon-bar-yochai» = true) ∧
    (¬ forgotten (some «rabbi-shimon-b-yehudah») o w r) :=
  ⟨by decide, fun hf => hf.2.2 rfl i h⟩

theorem quantifier : (participant «rabbi-shimon-b-yehudah» = true ∧
     participant «shimon-bar-yochai» = true) ∧
    (closing.drop 2 = ["כָּל", "אָדָם."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RememberedSheaf
