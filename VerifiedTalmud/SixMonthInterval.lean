import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SixMonthInterval
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 1:2:10.
MODELING: Joshua ben Levi’s interval of six months is modeled in whole elapsed months from a known initial transition. No individual status is inferred. -/

def sixMonthInterval (p : Person) (start : Nat) (finish : Nat) := p=«rabbi-yehoshua-b-levi» ∧ (finish=start+6)

def attribution10 : List String := ["אַתְיָיא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "אָמַר", "יִבְדְקוֹ", "דַדֶּיהָ.", "מַה.", "כְּרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אָמַר.", "עַד", "שֶׁיַּרְבֶּה", "שָׁחוֹר.", "וְהוּא", "דְאָמַר", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אֵין", "בֵּין", "יְמוֹת", "הַנַּעֲרוּת", "לִימוֹת", "הַבַּגְרוּת", "אֶלָּא", "שִׁשָּׁה", "חֳדָשִים", "בִּלְבַד.", "וְאָמַר", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִִבִּי", "יוֹחָנָן.", "אֵין", "עוֹשִׂין", "מַעֲשֶׂה.", "הָדָא", "דְתֵימַר", "בְּתוֹךְ", "הַזְּמָן.", "אֲבָל", "לְאַחַר", "הַזְּמַן", "עוֹשִׂין", "מַעֲשֶׂה.", "בְּרַם", "הָכָא", "סָפֵיק", "רָבָה", "שָׁחוֹר", "סָפֵק", "לֹא", "רָבָה", "שָׁחוֹר", "כּוֹפוֹ", "אֲנִי", "לִיתֵּן", "גֵט.", "רָבָה", "הַשָּׁחוֹר", "אֵינוֹ", "נוֹגֵעַ", "בַּגֵּט."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 3).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution10.drop 9).take 2 = ["כְּרִבִּי", "יוּדָה."]) else
  if p = «rabbi-abahu» then decide ((attribution10.drop 34).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution10.drop 37).take 2 = ["רִִבִּי", "יוֹחָנָן."]) else
  false

theorem criterion (start : Nat) (finish : Nat) (h : sixMonthInterval «rabbi-yehoshua-b-levi» start finish) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (start=finish-6 ∧ 6≤finish) := by
  refine ⟨by decide, ?_⟩
  unfold sixMonthInterval at *
  grind

theorem consequence (start : Nat) (finish : Nat) (h : sixMonthInterval «rabbi-yehoshua-b-levi» start finish) (x y : Nat) (k : sixMonthInterval «rabbi-yehoshua-b-levi» x y) : (participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yehudah-b-ilai» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true) ∧
    (finish-y=start-x) := by
  refine ⟨by decide, ?_⟩
  unfold sixMonthInterval at *
  grind

end Talmud.SixMonthInterval
