import VerifiedTalmud.Catalog
/-! 8:4:6. The first flag selects Rabbi Yosei’s view that the wild ox is a wild animal. He is taken as Rabbi Yosei ben Ḥalafta, who disputes this in the Mishna. On his view the pair is forbidden. -/
namespace Talmud.WildOxAndOx
open Catalog

def words : List String := ["שׁוֹר", "בַּר", "מִין", "בְּהֵמָה.", "רַבָּנִין", "אָמְרִין", "מִיכֹּא", "הֲוָה", "וְעָרַק", "לְתַמָּן.", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "עִוקָּרֵיהּ", "מִן", "תַּמָּן", "הֲוָה.", "הָא", "שׁוֹר", "עִם", "שׁוֹר", "בַּר", "אֵינָן", "כִּלְאַיִם", "דְּלֹא", "כְרִבִּי", "יוֹסֵה", "דְּרִבִּי", "יוֹסֵה", "אָמַר", "כִּלְאַיִם.", "וְאִילֵּין", "דִּמְתַרְגְּמִין", "וְתוֹרֵי", "בַּר", "וְרִאמְנִין", "כְּרִבִּי", "יוֹסֵה."]

abbrev kilayim (wildOxIsWildAnimal pairedWithOx : Bool) : Bool := wildOxIsWildAnimal && pairedWithOx

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 4 = ["רִבִּי", "יוֹסֵי", "אוֹמֵר", "עִוקָּרֵיהּ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 17).take 10 = ["הָא", "שׁוֹר", "עִם", "שׁוֹר", "בַּר", "אֵינָן", "כִּלְאַיִם", "דְּלֹא", "כְרִבִּי", "יוֹסֵה"]) ∧
    (kilayim false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 4 = ["דְּרִבִּי", "יוֹסֵה", "אָמַר", "כִּלְאַיִם."]) ∧
    (kilayim true true = true ∧ kilayim true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WildOxAndOx
