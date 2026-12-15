import VerifiedTalmud.Catalog
/-! 1:1:9. A person who injured another first must pay even if he was later injured himself. Jerusalem Talmud Rebbi Yose in Amoraic discussion is identified with rabbi-yose-b-zevida by the project’s convention. The first flag is that he injured first; the second that he was later injured. He pays the diminution in value. diminution is the value before less the value after. -/
namespace Talmud.RebbiYoseOnTheFirstInjurer
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹסֵי.", "הָדָא", "אָמְרָה.", "אָדָם", "שֶׁחָבַל", "בַּחֲבֵירוֹ", "תְּחִילָּה", "אַף", "עַל", "פִּי", "שֶׁחָזַר", "וְנַעֲשֶׂה", "נִזָּק", "חַיָיב.", "דִּכְתִיב", "וּמַכֶּה", "בְהֵמָה", "יְשַׁלְּמֶנָּה.", "יְשַׁלֵּם", "פְּחָתָהּ."]

abbrev pays (injuredFirst laterInjured : Bool) : Bool := if laterInjured then injuredFirst else injuredFirst
abbrev diminution (before after : Nat) : Nat := before - after

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 5).take 10 = ["אָדָם", "שֶׁחָבַל", "בַּחֲבֵירוֹ", "תְּחִילָּה", "אַף", "עַל", "פִּי", "שֶׁחָזַר", "וְנַעֲשֶׂה", "נִזָּק"]) ∧
    (pays true l = true ∧ pays true true = pays true false ∧ pays false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (a d : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 17).take 4 = ["וּמַכֶּה", "בְהֵמָה", "יְשַׁלְּמֶנָּה.", "יְשַׁלֵּם"]) ∧
    (diminution (a + d) a = d ∧ diminution a a = 0) := by
  refine ⟨by decide, ?_⟩
  simp [diminution]

end Talmud.RebbiYoseOnTheFirstInjurer
