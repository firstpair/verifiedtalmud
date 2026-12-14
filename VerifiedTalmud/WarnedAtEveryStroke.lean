import VerifiedTalmud.Catalog
/-! 4:4:3. One flogging for each warned stroke is an assumption; the text says only that he is warned at every stroke and flogged once the stone is detached. The Rabbi Yose who draws the inference is not identified here. -/
namespace Talmud.WarnedAtEveryStroke
open Catalog

def words : List String := ["רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַחוֹצֵב", "צֶלֶם", "לָעֲבוֹדָה", "זָרָה.", "אַף", "עַל", "גַּב", "דְּאַתְּ", "אָמַר.", "אֵין", "קַרְקַע", "נֶאֱסָר.", "מַתְרִין", "בּוֹ", "עַל", "כָּל", "סִיתּוּת", "וְסִיתּוּת.", "לִכְשֶׁיִּתָּלֵשׁ", "לוֹקֶה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אַתְּ", "שְׁמַע", "מִינָּהּ.", "הָעוֹשֶׂה", "צֶלֶם", "לָעֲבוֹדָה", "זָרָה.", "אַף", "עַל", "גַּב", "דְּאַתְּ", "אָמַר.", "אֵין", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "רוּחַ", "חַיִּים", "נֶאֱסַר.", "מַתְרִין", "בּוֹ", "עַל", "כָּל", "קוּרְנָס", "וְקוּרְנָס.", "לִכְשֶׁיִּיגָּמֵר", "לוֹקֶה."]

abbrev lashes (strokes : Nat) (detached : Bool) : Nat := if detached then strokes else 0
abbrev flogged (warned finished : Bool) := warned && finished

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 0).take 3 = ["רִבִּי", "הִילָא", "בְשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 4).take 2 = ["שִׁמְעוֹן", "בֶּן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 19).take 5 = ["מַתְרִין", "בּוֹ", "עַל", "כָּל", "סִיתּוּת"]) ∧
    (lashes 3 true = 3 ∧ lashes 3 false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-ila-jerusalem» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 49).take 5 = ["מַתְרִין", "בּוֹ", "עַל", "כָּל", "קוּרְנָס"]) ∧
    (flogged true f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.WarnedAtEveryStroke
