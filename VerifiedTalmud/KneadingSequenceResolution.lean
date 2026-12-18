import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 5:1:10. Rabbi Yose reconciles reports attributed to Hizkiyah by reversing designation and kneading.
MODEL: Test allocation to the two explanations by strict event order. Leave simultaneous events and ambiguous personal identities open.
-/
namespace Talmud.KneadingSequenceResolution
open Catalog

def test (k d : Nat) := k<d

def attribution10 : List String := ["חִזְקִיָּה", "אָמַר", "אֲפִילוּ", "חוּלִין", "שֶׁשָּׁם", "לֹא", "יֵאָכְלוּ", "אֶלָּא", "נִיקּוּדִים", "מִפְּנֵי", "חַלָּתָן.", "מִילְתֵיהּ", "אָמְרָה", "אִיסּוּר", "זָרוּת", "בָּטֵל", "וְאִיסּוּר", "טוּמְאָה", "לֹא", "בָטֵל.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דְּחִזְקִיָּה", "תַּמָּן", "הוּא", "אָמַר", "כַּמָּה", "יְהֵא", "בְעִיסָּה", "וִיהֵא", "יָכוֹל", "לַעֲשׂוֹתָהּ", "בְּטָהֳרָה", "חִזְקִיָּה", "אָמַר", "שְׁתוּת", "אַרְבַּע", "קַבִּין", "וְאַרְבָּעַת", "קַבִּין.", "וָכָא", "הוּא", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "יוֹסֵי", "תַּמָּן", "בְּשֶׁגִּיבֵּל", "וְאַחַר", "כָּךְ", "הִפְרִישׁ.", "בְּרַם", "הָכָא", "בְּשֶׁהִפְרִישׁ", "וְאַחַר", "כָּךְ", "גִּיבֵּל."]

def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((attribution10.drop 0).take 3 = ["חִזְקִיָּה", "אָמַר", "אֲפִילוּ"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 45).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem criterion (k d : Nat) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬test k d ∧ ¬test d k ↔ k=d) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (k d x : Nat) (q : test k d) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (test d (k+x) ↔ d-k<x) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.KneadingSequenceResolution
