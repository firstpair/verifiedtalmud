import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.MaintenancePriority
open Catalog
set_option autoImplicit false

def maintenance (p : Person) (m k l : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (m ∧ ¬k ∧ ¬l)

def attribution3 : List String := ["תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל", "בַּר", "יוֹסֵף", "מִשּׁוּם", "אַבָּיֵי.", "הָיָה", "בַת", "מַאֲכֶלֶת.", "רִבִּי", "אִימִּי", "בְשֵּׁם", "רִבִּי", "יוֹחָנָן.", "שֶׁכֵּן", "הָיָה", "רְאוּיָה", "לְתוֹפְשָׂן", "מִן", "הַמְּזוֹנוֹת.", "וְאִשָּׁה", "אֵינָהּ", "רְאוּיָה", "לְתוֹפְשָׂן", "מִן", "הַמְּזוֹנוֹת.", "רְאוּיָה", "הִיא", "לִתְבוֹעַ", "כְּתוּבָּתָהּ", "וּלְאַבֵּד", "כְּתוּבָּתָהּ.", "וְקַשְׁיָא", "כְּתוּבָּה", "מִדְּבַר", "תּוֹרָה", "וּמָזוֹן", "הַבָּנוֹת", "מִדִּבְרֵיהֶן", "וְדִבְרֵיהֶן", "עוֹקְרִין", "דְּבַר", "תּוֹרָה.", "כְּמָאן", "דָּמַר.", "מֵאֵילֵיהֶן", "קִיבְּלוּ", "עֲלֵיהֶן", "אֶת", "הַמַּעְשְׂרוֹת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-yose» then decide ((attribution3.drop 1).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בַּר", "יוֹסֵף"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((attribution3.drop 5).take 2 = ["מִשּׁוּם", "אַבָּיֵי."]) else
  if p = «rabbi-ammi» then decide ((attribution3.drop 10).take 2 = ["רִבִּי", "אִימִּי"]) else
  false

theorem objection (m k l : Prop) : (participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ammi» = true) ∧
    ((m ∧ ¬maintenance «rabbi-yochanan-b-napacha» m k l) ↔ m ∧ (k ∨ l)) := by
  refine ⟨by decide, ?_⟩
  unfold maintenance at *
  grind

theorem remove (m k l : Prop) (x : m) : (participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yose-b-chalafta» = true ∧
     participant «rabbi-ammi» = true) ∧
    ((maintenance «rabbi-yochanan-b-napacha» m False l ∨ maintenance «rabbi-yochanan-b-napacha» m k False) ↔ ¬(k ∧ l)) := by
  refine ⟨by decide, ?_⟩
  unfold maintenance at *
  grind

end Talmud.MaintenancePriority
