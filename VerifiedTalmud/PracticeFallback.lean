import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PracticeFallback
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 7:3:2.
MODELING: Abun generalizes Joshua ben Levi’s instruction to consult public practice where a ruling is uncertain and its import unknown. Represent practice as one observed yes or no. A failed trigger means this fallback is silent. -/

def directs (via teacher : Person) (weak known practice decision : Prop) :=
  via = «rabbi-abun-jerusalem» ∧ teacher = «rabbi-yehoshua-b-levi» ∧
  weak ∧ ¬known ∧ (practice ↔ decision)

def attribution2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "אֶלְעָזָר.", "כֵּינִי", "מַתְנִיתָא.", "עֲבָדֶיהָ", "יֹאכֵלוּ.", "עֲבָדָיו", "לֹא", "יֹאכֵלוּ.", "דִּלֹ", "כֵן", "הִיא", "אוֹכֶלֶת", "וַעֲבָדֶיהָ", "אֵינָן", "אוֹכְלִין.", "רִבִּי", "יֹאשִׁיָּה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אִם", "מִזּוֹ", "אֲפִילוּ", "הִיא", "לֹא", "תֹאכֵל.", "אָמַר", "רִבִּי", "חַגַּיי", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "לֹא", "דְרִבִּי", "יוֹחָנָן", "פְּלִיג.", "לֹא", "אָמַר", "אֶלָּא", "מִזּוֹ", "אֲפִילוּ", "הִיא", "לֹא", "תֹאכֵל.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אָמַר.", "צֵא", "וּרְאֵה", "הֵיאַךְ", "הַצִּיבּוּר", "נוֹהֵג.", "רִבִּי", "אָבוּן", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "וְלֹא", "דְבַר", "הֲלָכָה", "זוֹ.", "אֶלָּא", "כָּל", "הֲלָכָה", "שֶׁהִיא", "רוֹפֶפֶת", "בְּבֵית", "דִּין", "וְאֵין", "אַתְּ", "יוֹדֵעַ", "מַה", "טִיבָהּ", "צֵא", "וּרְאֵה", "הֵיאַךְ", "הַצִּיבּוּר", "נוֹהֵג", "וּנְהוֹג.", "וַאֲנָן", "חָמֵיי", "צִיבּוּרָא", "דְּלָא", "מֵיכְלוֹן.", "אָמַר", "רִבִּי", "יוֹסֵה.", "הָדָא", "אָמְרָה", "אֵין", "העבד", "פּוֹסֵל", "אֶת", "מִי", "שֶׁהוּא", "רָאוּי", "לֶאֱכוֹל", "וְלֹא", "מַאֲכִיל", "אֶת", "מִי", "שֶׁאֵינוֹ", "רָאוּי", "לֵאֱכוֹל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution2.drop 2).take 2 = ["רִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-yoshiah» then decide ((attribution2.drop 18).take 2 = ["רִבִּי", "יֹאשִׁיָּה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 20).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-haggai» then decide ((attribution2.drop 30).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution2.drop 32).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵה."]) else
  false

theorem consistency (w k a b d : Prop)
    (x : directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k a d)
    (y : directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k b d) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (a ↔ b) := by
  refine ⟨by decide, ?_⟩
  unfold directs at *
  grind

theorem possible (w k a b : Prop) :
    (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-yoshiah» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-haggai» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((∃ d, directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k a d ∧
     directs «rabbi-abun-jerusalem» «rabbi-yehoshua-b-levi» w k b d) ↔
     w ∧ ¬k ∧ (a ↔ b)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨d,x,y⟩
    have h := consistency w k a b d x y
    unfold directs at x
    grind
  · intro h
    exact ⟨a,by unfold directs; grind⟩

end Talmud.PracticeFallback
