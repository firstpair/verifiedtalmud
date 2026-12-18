import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThirdGeneration
open Catalog

/- SOURCE: Jerusalem Yevamot 8:2:6, Benjamin's plan and
Rabbi Akiva's correction, reported by Rabbi Yehuda. Benjamin
proposes a convert for his son. Rabbi Akiva requires the
daughter of a convert so that the grandson is third on both
sides.

MODELING: use generation one for a convert. Count the two
paths separately. Benjamin's concrete proposal supplies no
general paternal-only rule. The model extends the "both sides"
test arithmetically, without applying it to any other population
or deciding how generation numbers are transmitted at later
marriages. -/
structure Paths where
  father : Nat
  mother : Nat

def proposal (reporter subject : Person) (p : Paths) :=
  reporter = «rabbi-yehudah-b-ilai» ∧ subject = «benjamin-egyptian-convert» ∧
  p.father = 2 ∧ p.mother = 1

def bothSides (teacher : Person) (p : Paths) :=
  teacher = Person.akiva ∧ 3 ≤ p.father + 1 ∧ 3 ≤ p.mother + 1

def attribution6 : List String := ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוּדָה", "מַמְזֵר", "לֹא", "יִשָּׂא", "מַמְזֶרֶת.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא", "דָּמַר", "רִבִּי", "אִימִּי", "תַּנֵּי", "רִבִּי", "יַעֲקֹב", "גֶּבַּלָּיָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "רִבִּי", "יִצְחָק", "בַּר", "טֶבְלַיי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דִּבְרֵי", "רִבִּי", "יְהוּדָה", "מַמְזֵר", "לֹא", "יִשָּׂא", "מַמְזֶרֶת", "כְּדֵי", "שֶׁיִּתְכַּלּוּ", "מַמְזֵירִין", "מִן", "הָעוֹלָם.", "וְדִכְוָותָהּ", "עֲמּוֹנִי", "לֹא", "יִשָּׁא", "עֲמּוֹנִית.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "עַל", "דְּרַבָּנִין", "נִצְרְכָה.", "דְּאִין", "יִסְבּוֹר", "רִבִּי", "יוּדָה", "גֵּירִין", "פְּסוּלִין", "קְהַל", "יי", "אִינּוּן.", "לִישָּׂא", "עֲמּוֹנִית", "אֵינוֹ", "יָכוֹל", "שֶׁהוּא", "קְהַל", "יי", "אֶצְלָהּ.", "לִישָּׂא", "מִצְרִית", "אֵינוֹ", "יָכוֹל", "שֶׁהוּא", "קְהַל", "יי", "אֶצְלָהּ.", "אָמַר", "רִבִי", "מַתַּנְיָה.", "מְשַׁחְרְרִין", "לוֹ", "שִׁפְחָה.", "וְדִכְוָותָהּ", "מִצְרִי", "לֹא", "יִשָּׂא", "מִצְרִית.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "תַּנֵּי", "רִבִּי", "אַבָּהוּ", "קוֹמֵי", "רִבִּי", "יוֹחָנָן.", "אָמָר", "רִבִּי", "יוּדָה.", "בִּנְיָמִן", "גֵּר", "מִצְרִי", "הָיָה", "מִתַּלְמִידָיו", "שֶׁלְּרִבִּי", "עֲקִיבָה.", "אָמַר.", "אֲנִי", "גֵּר", "מִצְרִי", "נָשׂוּי", "לְגִיּוֹרֶת", "מִצְרִית.", "בְּנִי", "בֶן", "גֵּר", "מִצְרִי", "וַאֲנִי", "מַשִּׂיאוֹ", "לְגִיּוֹרֶת", "מִצְרִית.", "נִמְצָא", "בֶּן", "בְּנִי", "כָשֵׁר", "לָבוֹא", "בְקָהָל.", "אָמַר", "לוֹ", "רִבִּי", "עֲקִיבָה.", "לֹא", "בְנִי.", "אֶלָּא", "אַף", "אַתָּה", "הַשִּׂיאוֹ", "לְבַת", "גִּיּוֹרֶת", "מִצְרִית", "כְּדֵי", "שֶׁיְּהוּ", "שְׁלֹשָׁה", "דוֹרוֹת", "מִיכָּן", "וּשְׁלֹשָׁה", "דוֹרוֹת", "מִיכָּן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((attribution6.drop 12).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rebbi-jacob-from-gebal» then decide ((attribution6.drop 15).take 3 = ["רִבִּי", "יַעֲקֹב", "גֶּבַּלָּיָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution6.drop 19).take 4 = ["רִבִּי", "יוֹחָנָן", "רִבִּי", "יִצְחָק"]) else
  if p = «isaac-bar-tevelai» then decide ((attribution6.drop 21).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "טֶבְלַיי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution6.drop 26).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution6.drop 48).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rebbi-mattaniah» then decide ((attribution6.drop 81).take 2 = ["רִבִי", "מַתַּנְיָה."]) else
  if p = «rabbi-abahu» then decide ((attribution6.drop 95).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem discrepancy (p : Paths)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (p.father + 1 = 3 ∧ p.mother + 1 = 2 ∧ ¬ bothSides Person.akiva p) := by
  refine ⟨by decide, ?_⟩
  simp [h.2.2.1,h.2.2.2,bothSides]

theorem both_parents (p : Paths) :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (bothSides Person.akiva p ↔ 2 ≤ min p.father p.mother) := by
  refine ⟨by decide, ?_⟩
  simp [bothSides]
  omega

theorem repair (p : Paths) (extra : Nat)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (bothSides Person.akiva {p with mother := p.mother + extra} ↔ 1 ≤ extra) := by
  refine ⟨by decide, ?_⟩
  simp [bothSides,h.2.2.1,h.2.2.2]
  omega

theorem paternal_change_insufficient (p : Paths)
    (h : proposal «rabbi-yehudah-b-ilai» «benjamin-egyptian-convert» p) :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (∀ extra, ¬ bothSides Person.akiva {p with father := p.father + extra}) := by
  refine ⟨by decide, ?_⟩
  simp [bothSides,h.2.2.2]

theorem no_one_path_rule :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    (¬ ∃ rule : Nat → Prop, ∀ p, rule p.father ↔ bothSides Person.akiva p) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rule,h⟩
  have a := h ⟨2,1⟩
  have b := h ⟨2,2⟩
  simp [bothSides] at a b
  contradiction

theorem minimum_changes (p : Paths) (budget : Nat) :
    (participant «rabbi-ammi» = true ∧
     participant «rebbi-jacob-from-gebal» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «isaac-bar-tevelai» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rebbi-mattaniah» = true ∧
     participant «rabbi-abahu» = true) ∧
    ((∃ x y, x+y ≤ budget ∧ bothSides Person.akiva ⟨p.father+x,p.mother+y⟩) ↔
      (2-p.father) + (2-p.mother) ≤ budget) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨x,y,h,a⟩
    simp [bothSides] at a
    omega
  · intro h
    exact ⟨2-p.father,2-p.mother,h,rfl,by dsimp; omega,by dsimp; omega⟩

end Talmud.ThirdGeneration
