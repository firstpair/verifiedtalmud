import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.NeighborProtest
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 5:4:8.
MODELING: Use the attribution in the neighbor explanation, distinct from Idi’s wife interpretation. Record the catalog spelling of Qiris as a local name variant only. Model the stated sufficient condition for attribution, not an exhaustive liability rule. -/

def ground (p subject : Person) (able protested : Prop) :=
  p = «rebbi-qiris-from-irma» ∧ subject = «rabbi-elazar-b-azaryah» ∧ able ∧ ¬ protested
def wifeReading (p : Person) (wife : Prop) := p = «rebbi-idi-from-hotra» ∧ wife

def attribution8 : List String := ["גָּנִיבָה", "אָמַר.", "הֲלָכָה", "הִיא", "הָיָה", "מְלַמֵּד", "וּבָא.", "כְּדָא", "דִתְנָן.", "שֶׁלֹּא", "כִּרְצוֹן", "חֲכָמִים.", "תַּנֵּי", "רִבִּי", "יוּדָה", "בַּר", "פָּזִי", "רַב", "דְּלָיָיה.", "אָמְרוּ", "לוֹ.", "אוֹ", "עֲמוֹד", "מִבֵּינוֹתֵינוּ", "אוֹ", "הַעֲבֵר", "רְצוּעָה", "מִבֵּין", "קַרְנֶיהָ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "שֶׁהָיָה", "מַתְרִיס", "כְּנֶגְדָּן.", "אָמַר", "רִבִּי", "חֲנַנְיָה.", "פַּעַם", "אַחַת", "יָצְאָת", "וְהִשְׁחִירוּ", "שִׁינָּיו", "מִן", "הַצּוֹמוֹת.", "אָמַר", "רִבִּי", "אִידִי", "דְּחוּטְרֵיהּ.", "אִשְׁתּוֹ", "הָיָית.", "וּמְנַיִין", "שֶׁאִשְׁתּוֹ", "קְרוּיָה", "עֶגְלָה.", "לוּלֵא", "חֲרַשְׁתֶּם", "בְּעֶגְלָתִי", "לֹא", "מְצָאתֶם", "חִידָתִי.", "תַּמָּן", "אָמְרִין.", "שְׁכֵינָתוֹ", "הָיְתָה.", "וְיֵשׁ", "אָדָם", "נֶעֱנַשׁ", "עַל", "שְׁכֵינָתוֹ.", "אָמַר", "רִבִּי", "קִירִיס", "דִּידְמָא.", "לְלַמְּדָךְ", "שֶׁכָּל", "מִי", "שֶׁהוּא", "סֶפֵּיקָא", "בְיָדוֹ", "לִמְחוֹת", "וְאֵינוֹ", "מַמְחֶה", "קַלְקָלָתוֹ", "תְלוּיָה", "בוֹ."]

def participant (p : Person) : Bool :=
  if p = «geniva» then decide ((attribution8.drop 0).take 2 = ["גָּנִיבָה", "אָמַר."]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((attribution8.drop 13).take 4 = ["רִבִּי", "יוּדָה", "בַּר", "פָּזִי"]) else
  if p = «delaya-cow-strap» then decide ((attribution8.drop 17).take 2 = ["רַב", "דְּלָיָיה."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution8.drop 30).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 38).take 2 = ["רִבִּי", "חֲנַנְיָה."]) else
  if p = «samson» then decide ((attribution8.drop 57).take 3 = ["לוּלֵא", "חֲרַשְׁתֶּם", "בְּעֶגְלָתִי"]) else
  false

theorem distinctExplanation (a protest : Prop) :
    (participant «geniva» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «delaya-cow-strap» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «samson» = true) ∧
    ((¬ ∀ wife : Prop,
      (wifeReading «rebbi-idi-from-hotra» wife ∨
        ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a protest) →
        wifeReading «rebbi-idi-from-hotra» wife) ↔ a ∧ ¬ protest) := by
  refine ⟨by decide, ?_⟩
  simp only [ground,wifeReading,eq_self,true_and]
  constructor
  · grind
  · exact fun h u => u False (.inr h)

theorem insufficient (a : Prop) :
    (participant «geniva» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «delaya-cow-strap» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «samson» = true) ∧
    ((ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a False ∧
      ¬ ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» a True) ↔ a) := by
  refine ⟨by decide, ?_⟩
  simp [ground]

theorem inference (able protest attributed : Prop)
    (h : ground «rebbi-qiris-from-irma» «rabbi-elazar-b-azaryah» able protest → attributed)
    (no : ¬ attributed) :
    (participant «geniva» = true ∧
     participant «rabbi-yehudah-b-pazi» = true ∧
     participant «delaya-cow-strap» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-chanina-b-chama» = true ∧
     participant «samson» = true) ∧
    (able → protest) := by
  refine ⟨by decide, ?_⟩
  intro a
  exact Classical.byContradiction (fun p => no (h ⟨rfl,rfl,a,p⟩))

end Talmud.NeighborProtest
