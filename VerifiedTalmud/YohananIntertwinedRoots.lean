import VerifiedTalmud.Catalog
/-! 2:10:3. Assume the universal overlap premise used in the argument. A rule excluding overlap would then exclude even otherwise eligible produce. Compare Rabbi Yohanan’s position with the hypothetical exclusion, holding other conditions fixed. -/
namespace Talmud.YohananIntertwinedRoots
open Catalog

def words : List String := ["[רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֵין", "שָׁרָשִׁים", "לְעִינְיַין", "הַבִּיכּוּרִים", "כְּלוּם.]", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְיֵאוּת", "אָמַר.", "שֶׁאִם", "אוֹמֵר", "שָׁרָשִׁין", "עִיקָּר", "הֵן", "לַבִּיכּוּרִים", "לֹא", "הָיָה", "אָדָם", "יָכוֹל", "לְהָבִיא", "בִיכּוּרִים", "מֵעוֹלָם.", "מִפְּנֵי", "שֶׁשָּׁרָשִׁין", "שֶׁלָּזֶה", "יוֹצְאִין", "לְתוֹךְ", "שָׁרָשָׁיו", "שֶׁלָּזֶה", "וְשֶׁלָּזֶה", "בְשֶׁלָּזֶה.", "לְפוּם", "כֵּן", "אָמַר", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אֵין", "שָׁרָשִׁין", "לְעִנְיַין", "בִּיכּוּרִים", "כְּלוּם."]

abbrev hypothetical (eligible overlap : Bool) := eligible && !overlap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 12).take 1 = ["יוֹסֵי."]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 10).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."] ∧
     (words.drop 15).take 6 = ["שֶׁאִם", "אוֹמֵר", "שָׁרָשִׁין", "עִיקָּר", "הֵן", "לַבִּיכּוּרִים"] ∧
     (words.drop 21).take 7 = ["לֹא", "הָיָה", "אָדָם", "יָכוֹל", "לְהָבִיא", "בִיכּוּרִים", "מֵעוֹלָם."]) ∧
    (hypothetical e true = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e o : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 45).take 5 = ["אֵין", "שָׁרָשִׁין", "לְעִנְיַין", "בִּיכּוּרִים", "כְּלוּם."]) ∧
    (hypothetical e o ≠ e ↔ e = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases o <;> decide

end Talmud.YohananIntertwinedRoots
