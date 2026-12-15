import VerifiedTalmud.Catalog
/-! 3:6:3. The local report identifies the lily. Isaac identifies the peak. These labels follow the aligned reading. This predicate records a cited ground for qualification. The first description denies penetration and the comparison denies loss. It does not resolve other defects. -/
namespace Talmud.HaqulaOnTheEtrogTip
open Catalog

def words : List String := ["נִיטְּלָה", "פִיטְמָתוֹ.", "תַּמָּן", "אָמְרִין.", "שׁוֹשַׁנְתּוֹ.", "רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָא", "אָמַר.", "פִּיקָא.", "נִּיקֵּב", "וְלֹא", "פִילֵּשׁ", "מִבִּפְנִים", "כָּשֵׁר.", "כַּהִיא", "דְתַנִּינָן", "תַּמָּן.", "נִיטַּל", "עוּקְצוֹ", "נִיקַּב", "וְלֹא", "חָסַר", "כָּל", "שֶׁהוּא", "כָּשֵׁר."]

inductive Tip where | lily | peak deriving DecidableEq
abbrev meaning (isaac : Bool) := if isaac then Tip.peak else Tip.lily
abbrev supportsValidity (through missing : Bool) := !through || !missing

def inPassage (p : Person) : Bool :=
  if p = «rebbi-isaac-b-haqula» then decide ((words.drop 5).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-isaac-b-haqula» = true ∧
     (words.drop 2).take 3 = ["תַּמָּן", "אָמְרִין.", "שׁוֹשַׁנְתּוֹ."] ∧
     (words.drop 5).take 6 = ["רִבִּי", "יִצְחָק", "בַּר", "חֲקוּלָא", "אָמַר.", "פִּיקָא."]) ∧
    (meaning true = .peak ∧ meaning false = .lily) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rebbi-isaac-b-haqula» = true ∧
     (words.drop 11).take 5 = ["נִּיקֵּב", "וְלֹא", "פִילֵּשׁ", "מִבִּפְנִים", "כָּשֵׁר."] ∧
     (words.drop 21).take 6 = ["נִיקַּב", "וְלֹא", "חָסַר", "כָּל", "שֶׁהוּא", "כָּשֵׁר."]) ∧
    (supportsValidity false false = true ∧ supportsValidity true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HaqulaOnTheEtrogTip
