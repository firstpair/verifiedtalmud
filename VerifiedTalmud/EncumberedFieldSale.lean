import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EncumberedFieldSale
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:5.
MODELING: Hold sale before enforcement fixed. Interpret Aha's temporary sale as recognition only up to enforcement, contrasted with Yose's denial at every time. -/

def temporary (sale : Nat) (claim : Nat) (now : Nat) := sale≤now ∧ now<claim

def neverSale  := False

def attribution5 : List String := ["הַמְּשַׁעְבֵּד", "שָׂדֶה", "לַחֲבֵירוֹ", "וְהָלַךְ", "וּמְכָרָהּ.", "רִבִּי", "אָחָא", "אָמַר", "מְכוּרָה", "לְשָׁעָה.", "רִבִּי", "יוֹסֵי", "אָמַר", "אֵינָהּ", "מְכוּרָה", "לְשָׁעָה.", "חֵיילֵיהּ", "דְּרִבִּי", "יוֹסֵי", "מִן", "הָדָא", "שׁוֹר", "מָצוּי", "הוּא", "לְהַבְרִיחוֹ.", "שָׂדֶה", "אֵינוֹ", "מָצוּי", "לְהַבְרִיחָהּ.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "מְכוּרָה", "לְבַעַל", "זְרוֹעַ.", "אָמַר", "רִבִּי", "יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָיה", "מְצוּיִן", "הֵן", "בַּעֲלֵי", "זְרוֹעַ", "לִיפּוֹל."]

def participant (p : Person) : Bool :=
  if p = «rav-aha» then decide ((attribution5.drop 5).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 10).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  if p = «rebbi-yudan-the-father-of-rebbi-mattaniah1» then decide ((attribution5.drop 36).take 5 = ["רִבִּי", "יוּדָן", "אָבוֹי", "דְרִבִּי", "מַתַּנְיָיה"]) else
  false

theorem observableDifference (sale : Nat) (claim : Nat) : (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true) ∧
    ((∃ t : Nat, temporary sale claim t ∧ ¬neverSale) ↔ sale<claim) := by
  refine ⟨by decide, ?_⟩
  unfold temporary neverSale
  constructor
  · grind
  · intro h; exact ⟨sale, ⟨Nat.le_refl _, h⟩, id⟩

theorem witnessToTheInterval (sale : Nat) (claim : Nat) (now : Nat) : (participant «rav-aha» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yudan-the-father-of-rebbi-mattaniah1» = true) ∧
    (temporary sale claim now → now-sale+(claim-now)=claim-sale ∧ 0<claim-now) := by
  refine ⟨by decide, ?_⟩
  unfold temporary at *
  grind

end Talmud.EncumberedFieldSale
