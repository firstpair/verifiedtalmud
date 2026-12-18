import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LunarAttendance
open Catalog

/- SOURCE: Jerusalem Talmud Megillah 4:4:6.
MODELING: Treat Samuel’s ten as a quorum minimum. Compare the size of a larger crowd as a proposed reference class, without attributing a larger quorum to Simon. -/

def enough (p : Person) (n : Nat) := p=«shmuel-(amora)» ∧ n≥10

def attribution6 : List String := ["תַּנֵּי", "שְׁמוּאֵל.", "אֵין", "קִידּוּשׁ", "הַחוֹדֶשׁ", "אֶלָּא", "בַעֲשָׂרָה.", "רִבִּי", "בָּא", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "נֶאֱמַר", "כָּאן", "עֵדָה", "וְנֶאֱמָר", "לְהַלָּן", "עַד", "מָתַי", "לָעֵדָה", "הָרָעָה", "הַזֹּאת.", "מָה", "עֵדָה", "הָאֲמוּרָה", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה.", "אָמַר", "רִבִּי", "סִימוֹן.", "נֶאֱמַר", "כָּאן", "תּוֹךְ", "וְנֶאֱמָר", "לְהַלָּן", "וַיָּבֹאוּ", "בְּנֵי", "יִשְׂרָאֵל", "לִשְׁבּוֹר", "בְּתוֹךְ", "הַבָּאִים.", "מַה", "תּוֹךְ", "שֶׁנֶּאֱמַר", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "אם", "מִתּוֹךְ", "אַתְּ", "לָמֵד.", "סַגִּין", "אִינּוּן.", "[אֶלָּא", "נֶאֱמַר", "כָּאן", "בְּנֵי", "יִשְׂרָאֵל", "וְנֶאֱמָר", "לְהַלָּן", "בְּנֵי", "יִשְׂרָאֵל.", "מַה", "לְהַלָּן", "עֲשָׂרָה", "אַף", "כָּאן", "עֲשָׂרָה.]."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((attribution6.drop 7).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rabbi-assi» then decide ((attribution6.drop 9).take 2 = ["רִבִּי", "יָסָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 12).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-simon» then decide ((attribution6.drop 33).take 2 = ["רִבִּי", "סִימוֹן."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution6.drop 56).take 4 = ["רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem crowd (n others : Nat) : (participant «rabbi-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (enough «shmuel-(amora)» n ∧ n < 10 + others ↔ n ≥ 10 ∧ n - 10 < others) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  grind

theorem join (n k : Nat) : (participant «rabbi-abba» = true ∧
     participant «rabbi-assi» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-simon» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true) ∧
    (enough «shmuel-(amora)» (n+k) ↔ 10-n ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold enough at *
  grind

end Talmud.LunarAttendance
