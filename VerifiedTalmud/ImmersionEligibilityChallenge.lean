import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 7:5:3. Rabbi Hiyya’s permission after immersion is contrasted with a classification as illicit intercourse.
MODEL: Restrict to the specified wives and presume all unrelated requirements met. Test the competing classification under assumptions that it reaches this case and would bar eating.
-/
namespace Talmud.ImmersionEligibilityChallenge
open Catalog

def test (v : Person) (i m e : Prop) := v=«rabbi-chiyya» ∧ ((i → e) ∧ (m → ¬e))

def attribution3 : List String := ["הָדָא", "מְסַיְיעֵא", "לְהַהוּא", "דְּתַנֵּי", "רִבִּי", "חִיָיה.", "אִשְׁתּוֹ", "שֶׁלַּחֵרֵשּׁ", "וְשֶׁלַּשׁוֹטֶה", "טוֹבֶלֶת", "מִחֵיק", "בַּעֲלָהּ", "וְאוֹכֶלֶת.", "וּדְלֹא", "כְרִבִּי", "לָעְזָר.", "דְּרִבִּי", "לָעְזָר", "אוֹמֵר.", "אַף", "הַפָּנוּי", "שֶׁבָּא", "עַל", "הַפְּנוּיה", "שֶׁלֹּא", "לְשֵׁם", "אִישּׁוּת", "הֲרֵי", "זוֹ", "בְעִילַת", "זְנוּת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shamua» then decide ((attribution3.drop 14).take 2 = ["כְרִבִּי", "לָעְזָר."]) else
  false

theorem criterion (i m : Prop) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    ((∃ e, test «rabbi-chiyya» i m e) ↔ ¬(i ∧ m)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · simp [test] <;> grind
  · intro h
    exact ⟨i, rfl, id, by grind⟩

theorem boundary (i m e : Prop) (h : test «rabbi-chiyya» i m e) :
    (participant «rabbi-elazar-b-shamua» = true) ∧
    (test «rabbi-chiyya» i m (¬e) ↔ ¬i ∧ ¬m) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ImmersionEligibilityChallenge
