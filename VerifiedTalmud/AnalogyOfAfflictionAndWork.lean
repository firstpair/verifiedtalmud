import VerifiedTalmud.Catalog
/-! 8:3:13. In the analogy with work, absence of the stated sanction rules out membership in the particular prohibition under discussion. Passing the sanction test alone leaves both assignments of the prohibition compatible with this one-way condition. An identification of all prohibited acts needs a further premise. -/
namespace Talmud.AnalogyOfAfflictionAndWork
open Catalog

def words : List String := ["כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "וְהָיְתָה", "לָכֶם", "לְחֻקַּת", "עוֹלָם", "בַּחֹדֶשׁ", "הַשְּׁבִיעִי.", "הִקִּישׁ", "מְלָאכָה", "לְעִינּוּי.", "מַה", "מְלָאכָה", "שֶׁאָסַרְתִּי", "לָךְ", "מְלָאכָה", "שֶׁחַיָיבִין", "עָלֶיהָ", "כָרֵת.", "אַף", "עִינּוּי", "שֶׁאָסַרְתִּי", "לָךְ", "עִינּוי", "שֶׁחַיָיבִין", "עָלָיו", "כָרֵת."]

def selected (banned karet : Bool) := banned = true → karet = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  false

theorem textualCase (b k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 11).take 3 = ["הִקִּישׁ", "מְלָאכָה", "לְעִינּוּי."] ∧
     (words.drop 22).take 8 = ["אַף", "עִינּוּי", "שֶׁאָסַרְתִּי", "לָךְ", "עִינּוי", "שֶׁחַיָיבִין", "עָלָיו", "כָרֵת."]) ∧
    (selected b k → k = false → b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases k <;> simp [selected]

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 8 = ["מַה", "מְלָאכָה", "שֶׁאָסַרְתִּי", "לָךְ", "מְלָאכָה", "שֶׁחַיָיבִין", "עָלֶיהָ", "כָרֵת."] ∧
     (words.drop 22).take 8 = ["אַף", "עִינּוּי", "שֶׁאָסַרְתִּי", "לָךְ", "עִינּוי", "שֶׁחַיָיבִין", "עָלָיו", "כָרֵת."]) ∧
    ((selected false k ∧ selected true k) ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  simp [selected]

end Talmud.AnalogyOfAfflictionAndWork
