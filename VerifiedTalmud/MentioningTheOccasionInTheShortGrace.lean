import VerifiedTalmud.Catalog
/-! 6:1:24. The first flag marks Rebbi Zeïra’s practice of mentioning the occasion in the short grace. Since Rebbi Zeïra was concerned, we must be concerned; without either reason one need not mention it. -/
namespace Talmud.MentioningTheOccasionInTheShortGrace
open Catalog

def words : List String := ["מַהוּ", "לְהַזְכִּיר", "בָּהּ", "מֵעֵין", "הַמְּאוֹרָע.", "אָמַר", "רִבִּי", "אַבָּא", "בַּר", "זְמִינָא", "רִבִּי", "זְעִירָא", "הֲוָה", "מַזְכִּיר", "בָּהּ", "מֵעֵין", "הַמְּאוֹרָע.", "אָמַר", "רִבִּי", "יִרְמְיָה", "הוֹאִיל", "וְחָשׁ", "לָהּ", "רִבִי", "זְעִירָא", "צְרִיכִין", "אָנוּ", "מֵיחוּשׁ."]

abbrev shouldMention (zeiraMentioned weMustBeConcerned : Bool) := zeiraMentioned || weMustBeConcerned

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zamina» then decide ((words.drop 7).take 3 = ["אַבָּא", "בַּר", "זְמִינָא"]) else
  if p = «rav-zera» then decide ((words.drop 11).take 1 = ["זְעִירָא"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 19).take 1 = ["יִרְמְיָה"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abba-b-zamina» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 6 = ["רִבִּי", "זְעִירָא", "הֲוָה", "מַזְכִּיר", "בָּהּ", "מֵעֵין"]) ∧
    (shouldMention true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-abba-b-zamina» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 20).take 7 = ["הוֹאִיל", "וְחָשׁ", "לָהּ", "רִבִי", "זְעִירָא", "צְרִיכִין", "אָנוּ"]) ∧
    (shouldMention false true = true ∧ shouldMention false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MentioningTheOccasionInTheShortGrace
