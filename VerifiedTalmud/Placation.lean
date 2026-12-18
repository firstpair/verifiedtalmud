import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.Placation
open Catalog

/- SOURCE: Jerusalem Yoma 8:7:1,4.
MODELING: A failed necessary condition precludes a conclusion.
Satisfying it does not entail atonement. Separately compare the
fractional stages of the two final cases in Eleazar’s answer to Mattia
using a six-part scale and the amounts described before the last stage. -/

def condition (sage : Person) (interpersonal appeased atoned : Prop) :=
  sage = «rabbi-elazar-b-azaryah» ∧ (atoned → interpersonal → appeased)

def attribution1 : List String := ["משנה:", "הָאוֹמֵר", "אֶחֱטָא", "וְאָשׁוּב", "אֶחֱטָא", "וְאָשׁוּב", "אֵין", "מַסְפִּיקִין", "בְּיָדוֹ", "לַעֲשׂוֹת", "תְּשׁוּבָה.", "אֶחֱטָא", "וְיוֹם", "הַכִּפּוּרִים", "מְכַפֵּר", "אֵין", "יוֹם", "הַכִּפּוּרִים", "מְכַפֵּר.", "עֲבֵירוֹת", "שֶׁבֵּין", "אָדָם", "לַמָּקוֹם", "יוֹם", "הַכִּפּוּרִים", "מְכַפֵּר", "וְשֶׁבֵּינוֹ", "לְבֵין", "חֲבֵירוֹ", "אֵין", "יוֹם", "הַכִּפּוּרִים", "מְכַפֵּר", "עַד", "שֶׁיְּרַצֶּה", "אֶת", "חֲבֵירוֹ.", "אֶת", "זוֹ", "דָּרַשׁ", "רַבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "מִכֹּל", "חַטֹּאתֵיכֶם", "לִפְנֵי", "יְיָ", "תִּטְהָרוּ.", "עֲבֵרוֹת", "שֶׁבֵּין", "אָדָם", "לַמָּקוֹם", "יוֹם", "הַכִּפּוּרִים", "מְכַפֵּר.", "וְשֶׁבֵּינוֹ", "לְבֵין", "חֲבֵרוֹ", "אֵין", "יוֹם", "הַכִּפּוּרִים", "מְכַפֵּר", "עַד", "שֶׁיְּרַצֶּה", "אֶת", "חֲבֵרוֹ.", "אָמַר", "רַבִּי", "עֲקִיבָה", "אַשְׁרֵיכֶם", "יִשְׂרָאֵל", "לִפְנֵי", "מִי", "אַתֶּם", "מִיטַּהֲרִין", "וּמִי", "מְטַהֵר", "אֶתְכֶם", "אֲבִיכֶם", "שֶׁבַּשָּׁמַיִם.", "שֶׁנֶּאֱמַר", "וְזָרַקְתִּי", "עֲלֵיכֶם", "מַיִם", "טְהוֹרִים", "וגו׳.", "וְאוֹמֵר", "מִקְוֵה", "יִשְׂרָאֵל", "יְיָ", "מַה", "מִקְוֵה", "מְטַהֵר", "אֶת", "הַטְּמֵאִים", "אַף", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "מְטַהֵר", "אֶת", "יִשְׂרָאֵל:"]
def attribution4 : List String := ["שָׁאַל", "רִבִּי", "מַתְיָה", "בֶּן", "חָרָשׁ", "אֶת", "רִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "בִישִׁיבָה.", "אָמַר", "לוֹ.", "שָׁמַעְתָּ", "אַרְבָּעָה", "חֲלוּקֵי", "כַפָּרָה", "שֶׁהָיָה", "רִבִּי", "יִשְׁמָעֵאל", "דּוֹרֵשׁ.", "אָמַר", "לוֹ.", "שְׁלשָׁה", "הֵם", "חוּץ", "מִן", "הַתְּשׁוּבָה.", "כָּתוּב", "אֶחָד", "אוֹמֵר", "שׁוּבוּ", "בָּנִים", "שׁוֹבָבִים.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "כִּי", "בַיּוֹם", "הַזֶּה", "יְכַפֵּר", "עֲלֵיכֶם.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "וּפָקַדְתִּי", "בְשֵׁבֶט", "פִּשְׁעָם", "וגו׳.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "אִם", "יְכוּפַּר", "הֶעָוֹן", "הַזֶּה", "לָכֶם", "עַד", "תְּמוּתוּן.", "הָא", "כֵיצַד.", "עָבַר", "עַל", "מִצְוַת", "עֲשֵׂה", "וְשָׁב", "מִיָּד.", "אֵינוֹ", "זָז", "מִמְּקוֹמוֹ", "עַד", "שֶׁיִמְחוֹל", "לוֹ.", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "שׁוּבוּ", "בָּנִים", "שׁוֹבָבִים.", "הָעוֹבֵר", "עַל", "מִצְוָה", "בְלֹא", "תַעֲשֶׂה", "וְשָׁב", "מִיַּד.", "הַתְּשׁוּבָה", "תוֹלָה", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפֵּר.", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "כִּי", "בַיּוֹם", "הַזֶּה", "יְכַפֵּר", "עֲלֵיכֶם.", "הָעוֹבֵר", "עַל", "כְּרִיתוֹת", "וּמִיתוֹת", "בֵּית", "דִּין", "בְּמֵזִיד", "הַתְּשׁוּבָה", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפְּרִין", "מֶחֱצָה.", "וְהַיִּיסּוּרִין", "בִּשְׁאָר", "יְמוֹת", "הַשָּׁנָה", "מְכַפְּרִין", "מֶחֱצָה.", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "וּפָקַדְתִּי", "בְשֵׁבֶט", "פִּשְׁעָם", "וּבִנְגָעִים", "עֲוֹנָם.", "אֲבָל", "מִי", "שֶׁנִּתְחַלֵּל", "בּוֹ", "שֵׁם", "שָׁמַיִם", "אֵין", "כֹּחַ", "לֹא", "בִּתְשׁוּבָה", "לִתְלוֹת", "וְלֹא", "בְיּוֹם", "הַכִּיפּוּרִם", "לְכַפֵּר", "וְלֹא", "בַיִּיסּוּרִין", "לְמָרֵק.", "אֶלָּא", "תְשׁוּבָה", "וְיוֹם", "הַכִּיפּוּרִים", "מְכַפְּרִין", "שְׁלִישׁ", "וְהַיִּיסוּרִין", "מְכַפְּרִין", "שְׁלִישׁ.", "וְהַמִּיתָה", "מְמָרֶקֶת", "בַּיִּיסוּרִין.", "עָלָיו", "הַכָּתוּב", "אוֹמֵר", "אִם", "יְכוּפַּר", "הֶעָוֹן", "הַזֶּה", "לָכֶם", "עַד", "תְּמוּתוּן.", "הָא", "לָמַדְנוּ", "שֶׁהַמִּיתָה", "מְמָרֶקֶת."]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution1.drop 68).take 2 = ["רַבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution4.drop 18).take 2 = ["רִבִּי", "יִשְׁמָעֵאל"]) else
  false

theorem possible (i p : Prop) :
    (participant «rabbi-akiva» = true) ∧
    ((∃ a, a ∧ condition «rabbi-elazar-b-azaryah» i p a) ↔ (i → p)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨a,h,_,k⟩
    exact k h
  · exact fun h => ⟨True,trivial,rfl,fun _ => h⟩

theorem independent {I : Type} (personal reconciled : I → Prop) :
    (participant «rabbi-akiva» = true) ∧
    ((∃ outcomes : I → Prop, (∀ i, outcomes i) ∧
      ∀ i, condition «rabbi-elazar-b-azaryah» (personal i) (reconciled i) (outcomes i)) ↔
      ∀ i, personal i → reconciled i) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨_,all,k⟩ i
    exact (k i).2 (all i)
  · exact fun h => ⟨fun _ => True,fun _ => trivial,fun i => ⟨rfl,fun _ => h i⟩⟩

theorem noSufficiency (i : Prop) :
    (participant «rabbi-akiva» = true) ∧
    (¬ ∀ a, condition «rabbi-elazar-b-azaryah» i True a → a) := by
  refine ⟨by decide, ?_⟩
  exact fun k => k False ⟨rfl,fun _ _ => trivial⟩

inductive Case where | halves | thirds deriving DecidableEq

def beforeLast (asker teacher : Person) (kind : Case) (units scale : Nat) :=
  asker = «rabbi-mattia-b-heresh» ∧ teacher = «rabbi-elazar-b-azaryah» ∧ 0 < scale ∧
  match kind with
  | .halves => units = scale
  | .thirds => 3*units = 2*scale

theorem separate (scale n : Nat) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    (¬ (beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .halves n scale ∧
       beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds n scale)) := by
  refine ⟨by decide, ?_⟩
  simp [beforeLast]
  omega

theorem remaining (scale n : Nat)
    (h : beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds n scale) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    (3*(scale-n) = scale ∧ n < scale) := by
  refine ⟨by decide, ?_⟩
  simp [beforeLast] at h
  omega

theorem jointUnits (scale : Nat) (h : 0 < scale) :
    (participant «rabbi-yishmael-b-elisha» = true) ∧
    ((∃ half third, half+half = scale ∧
      beforeLast «rabbi-mattia-b-heresh» «rabbi-elazar-b-azaryah» .thirds
        (third+third) scale) ↔ 6 ∣ scale) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨x,y,e,k⟩
    simp [beforeLast] at k
    omega
  · rintro ⟨d,rfl⟩
    exact ⟨3*d,2*d,by omega,by simp [beforeLast]; omega⟩

end Talmud.Placation
