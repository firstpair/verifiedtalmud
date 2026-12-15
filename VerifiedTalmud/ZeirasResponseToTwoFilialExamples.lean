import VerifiedTalmud.Catalog
/-! 1:1:25. Use the order of the mothers’ reports and distinguish the two later speakers. Leave Mana’s numbered identity open. Distinguish doing as Tarfon did from accepting what Ishmael accepted. This comparison models Zeira’s reflection alone. -/
namespace Talmud.ZeirasResponseToTwoFilialExamples
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מָנָא", "יְאוּת", "אִילֵּין", "טְחוֹנָיָא", "אָמְרִין", "כָּל", "בַּר", "נַשׁ", "וּבַר", "נַשׁ", "זְכוּתֵיהּ", "גַּו", "קוּפָּתֵהּ.", "אִימֵּיהּ", "דְּרִבִּי", "טַרְפוֹן", "אֲמַר", "לוֹן", "אָכִין", "וַאֲגִיבוּנָהּ", "אָכִין.", "אִימֵּיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל", "אֲמַר", "לוֹן", "אָכִן", "וַאֲגִיבוּנָהּ", "אָכִן.", "רִבִּי", "זְעִירָא", "הֲוָה", "מִצְטָעֵר", "וַאֲמַר", "הַלְּוַאי", "הָיָה", "לִי", "אַבָּא", "וְאִימָּא", "דְּאִיקְרִינְהוֹן", "דְּנִירַת", "גַּן", "עֵדֶן.", "כַּד", "שְׁמַע", "אִילֵּין", "תַּרְתֵּין", "אוּלְפָּנָיא", "אֲמַר", "בְּרִיךְ", "רַחְמָנָא", "דְּלֵית", "לִי", "לָא", "אַבָּא", "וְאִימָּא.", "לָא", "כְּרִבִּי", "טַרְפוֹן", "הֲוָה", "יְכִילְנָא", "עֲבִיד", "וְלָא", "כְּרִבִּי", "יִשְׁמָעֵאל", "הֲוִינָא", "מְקַבְּלָה", "עָלָי.", "אָמַר", "רִבִּי", "אָבוּן", "פָּטוּר", "אֲנִי", "מִכִּיבּוּד", "אָב", "וְאֵם.", "אָמְרוּ", "כַּד", "עִבְּרָת", "לֵיהּ", "אִימֵּיהּ", "מִית", "אָבוֹי", "כַּד", "יְלָדְתֵיהּ", "מֵיתָת."]

abbrev examples := [«rabbi-tarfon», «rabbi-yishmael-b-elisha»]
abbrev responses := [«rav-zera», «rabbi-abun-jerusalem»]
abbrev meetsBoth (acts accepts : Bool) := acts && accepts

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 16).take 2 = ["דְּרִבִּי", "טַרְפוֹן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 24).take 2 = ["דְּרִבִּי", "יִשְׁמָעֵאל"]) else
  if p = «rav-zera» then decide ((words.drop 31).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 71).take 2 = ["רִבִּי", "אָבוּן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 15).take 3 = ["אִימֵּיהּ", "דְּרִבִּי", "טַרְפוֹן"] ∧
     (words.drop 23).take 3 = ["אִימֵּיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל"] ∧
     (words.drop 31).take 4 = ["רִבִּי", "זְעִירָא", "הֲוָה", "מִצְטָעֵר"] ∧
     (words.drop 70).take 8 = ["אָמַר", "רִבִּי", "אָבוּן", "פָּטוּר", "אֲנִי", "מִכִּיבּוּד", "אָב", "וְאֵם."]) ∧
    (examples ++ responses = [«rabbi-tarfon», «rabbi-yishmael-b-elisha», «rav-zera», «rabbi-abun-jerusalem»] ∧ «rav-zera» ≠ «rabbi-abun-jerusalem») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     (words.drop 58).take 12 = ["לָא", "כְּרִבִּי", "טַרְפוֹן", "הֲוָה", "יְכִילְנָא", "עֲבִיד", "וְלָא", "כְּרִבִּי", "יִשְׁמָעֵאל", "הֲוִינָא", "מְקַבְּלָה", "עָלָי."]) ∧
    (meetsBoth a b = false ↔ a = false ∨ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ZeirasResponseToTwoFilialExamples
