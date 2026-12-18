import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NightLottery
open Catalog
set_option autoImplicit false

def participation (n l w : Prop) := ((n ∧ l → ¬w))

def attribution2 : List String := ["הלכה:", "בָּרִאשׁוֹנָה", "כָּל", "מִי", "שֶׁהוּא", "רוֹצֶה", "לִתְרוֹם", "אֶת", "הַמִּזְבֵּחַ", "כול׳.", "רִבִּי", "מָנָא", "בָעֵי.", "וְלָמָּה", "לֹא", "קָבְעוּ", "פַיִיס", "לִתְרוּמַת", "הַדֶּשֶׁן.", "אִיתָא", "חֲמִי.", "שְׁחִיטָה", "כְשֵׁירָה", "בְזָר.", "וְאַתְּ", "אָמַר.", "יֵשׁ", "לָהּ", "פַּיִיס.", "תְּרוּמַת", "הַדֶּשֶׁן", "אֲסוּרָה", "בְזָר.", "וְאַתְּ", "אָמַר.", "אֵין", "לָהּ", "פַּיִיס.", "חָזַר", "רִבִּי", "מָנָא", "וְאָמַר.", "שְׁחִיטָה", "אֵינָהּ", "כְּשֵׁירָה", "אֶלָּא", "בַיּוֹם.", "אֲבָל", "תְּרוּמַת", "הַדֶּשֶׁן", "כְּשֵׁירָה", "כָל", "הַלַּיְלָה.", "אִם", "אוֹמֵר", "אַתְּ.", "יְפַיֵס.", "אַף", "הוּא", "אֵינוֹ", "מַשְׁכִּים", "עַל", "הַסָּפֵק.", "מַאי", "חֲמִית", "מֵימוֹר", "כֵּן.", "כָּל", "הַלַּיְלָה", "וְהֵרִים.", "מִיכָּן", "לִתְרוּמַת", "הַדֶּשֶׁן", "שֶׁהִיא", "כְשֵׁירָה", "כָל", "הַלַּיְלָה."]

def participant (p : Person) : Bool :=
  if p = «mana-ash-removal» then decide ((attribution2.drop 10).take 3 = ["רִבִּי", "מָנָא", "בָעֵי."]) else
  false

theorem avoid (n l w : Prop) (h : participation n l w) (x : n) (y : w) : (participant «mana-ash-removal» = true) ∧
    (¬l) := by
  refine ⟨by decide, ?_⟩
  unfold participation at *
  grind

theorem contrast : (participant «mana-ash-removal» = true) ∧
    (participation False True True ∧ ¬participation True True True ∧ participation True False True) := by
  refine ⟨by decide, ?_⟩
  unfold participation at *
  grind

end Talmud.NightLottery
