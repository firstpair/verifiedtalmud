import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MourningIncrements
open Catalog
set_option autoImplicit false

def cups (a m t : Nat) := (a≤3 ∧ m=2+5+3 ∧ t=m+a)

def attribution14 : List String := ["תַּנִּי", "עֲשָׂרָה", "כּוֹסוֹת", "שׁוֹתִין", "בְּבֵית", "הָאָבֵל", "שְׁנַיִם", "לִפְנֵי", "הַמָּזוֹן", "וַחֲמִשָּׁה", "בְתוֹךְ", "הַמָּזוֹן.", "וּשְׁלֹשָׁה", "לְאַחַר", "הַמָּזוֹן.", "אֵילּוּ", "שְׁלֹשָׁה", "שֶׁל", "אַחַר", "הַמָּזוֹן.", "אֶחָד", "לְבִרְכַת", "הַמָּזוֹן", "וְאֶחָד", "לִגְמִילוּת", "חֲסָדִים.", "וְאֶחָד", "לְתַנְחוּמֵי", "אֲבֵילִים.", "וּכְשֶׁמֵּת", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "הוֹסִיפוּ", "עֲלֵיהֶן", "עוֹד", "שְׁלֹשָׁה", "אֶחָד", "לְחַזַּן", "הַכְּנֶסֶת", "וְאֶחָד", "לְרֹאשׁ", "הַכְּנֶסֶת", "וְאֶחָד", "לְרַבָּן", "גַּמְלִיאֵל.", "וְכֵיוָן", "שֶׁרָאוּ", "בֵּית", "דִּין", "שֶׁהָיוּ", "מִשְׁתַּכְּרִין", "וְהוֹלְכִין", "גָּזְרוּ", "עֲלֵיהֶן", "וְהֶחֱזִירוּם", "לִמְקוֹמָן."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution14.drop 30).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  if p = «rabban-gamliel» then decide ((attribution14.drop 45).take 2 = ["לְרַבָּן", "גַּמְלִיאֵל."]) else
  false

theorem excess (a m t : Nat) (x : cups a m t) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabban-gamliel» = true) ∧
    (10≤t ∧ t≤13 ∧ (t=13 ↔ a=3)) := by
  refine ⟨by decide, ?_⟩
  unfold cups at *
  grind

theorem restore (a m t k : Nat) (x : cups a m t) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabban-gamliel» = true) ∧
    (t-k=m ↔ k=a) := by
  refine ⟨by decide, ?_⟩
  unfold cups at *
  grind

end Talmud.MourningIncrements
