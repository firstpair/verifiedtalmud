import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:1:1,7–8.
MODEL: Compare two proposed extents. Use predicates on places, not
numerical areas. A brief tenure is independent evidence, not a map.
-/

namespace Talmud.BoundaryRestoration
open Catalog

abbrev Covers {α : Type} (a b : α → Prop) := ∀ x, a x → b x

def restoration {α : Type} (early late : Person) (a b : α → Prop) :=
  early = «joshua» ∧ late = «yerovam-(son-of-jehoash)» ∧ Covers a b

def attribution1 : List String := ["משנה:", "פֵּירוֹת", "חוּצָה", "לָאָרֶץ", "שֶׁנִּכְנְסוּ", "לָאָרֶץ", "חַיָיבִין", "בְּחַלָּה.", "יָצְאוּ", "מִכָּאן", "לְשָׁם", "רִבִּי", "לִיעֶזֶר", "מְחַיֵיב", "וְרִבִּי", "עֲקִיבָה", "פּוֹטֵר.", "עָפָר", "חוּצָה", "לָאָרֶץ", "הַבָּא", "בִסְפִינָה", "לָאָרֶץ", "חַיָיב", "בְּמַעְשְׂרוֹת", "וּבִשְׁבִיעִית.", "אָמַר", "רִבִּי", "יְהוּדָה", "אֵימָתַי", "בִּזְמַן", "שֶׁהַסְּפִינָה", "גוֹשֶׁשֶׁת.", "עִיסָּה", "שֶׁנִּילוֹשָׁה", "בְּמֵי", "פֵירוֹת", "חַיֶיבֶת", "בְּחַלָּה", "וְנֶאֱכֶלֶת", "בְּיָדַיִם", "מְסוֹאֲבוֹת.", "הָאִשָּׁה", "יוֹשֶׁבֶת", "וְקוֹצָה", "חַלָּתָהּ", "עֲרוּמָה", "מִפְּנֵי", "שֶׁהִיא", "יְכוֹלָה", "לְכַסּוֹת", "עַצְמָהּ", "אֲבָל", "לֹא", "הָאִישׁ."]
def attribution8 : List String := ["הֲווֹ", "בָּעֵיי", "מֵימַר", "מָה", "דְאָמַר", "תַּמָּן", "חַיָיב", "אוֹף", "הָכָא", "חַיָיב.", "מָה", "דְאָמַר", "תַּמָּן", "פָּטוּר", "אוֹף", "הָכָא", "פָטוּר.", "אֲפִילוּ", "כְּמָאן", "דְּאָמַר", "תַּמָּן", "פָּטוּר", "הָכָא", "חַיָיב.", "כֵּיוָן", "שֶׁנִּכְנְסוּ", "יִשְׂרָאֵל", "נִתְחַיְיבוּ.", "כְּתִיב", "הוּא", "הֵשִׁיב", "אֶת", "גְּבוּל", "יִשְׂרָאֵל", "מִלְּבוֹא", "חֲמָת", "עַד", "יָם", "הָעֲרָבָה", "כִּדְבַר", "יי", "אֱלֹהֵי", "יִשְׂרָאֵל", "אֲשֶׁר", "דִּבֶּר", "בְּיַד", "עַבְדּוֹ", "יוֹנָה", "בֶּן", "אֲמִתַּי", "הַנָּבִיא", "אֲשֶׁר", "מִגַּת", "הַחֵפֶר.", "רִבִּי", "חֲנַנְיָה", "וְרִבִּי", "מָנָא", "חַד", "אָמַר", "כָּל", "מָה", "שֶׁכִּיבֵּשׁ", "יְהוֹשֻׁעַ", "כִּיבֵּשׁ", "זֶה.", "וְחָרָנָה", "אָמַר", "יוֹתֵר", "מִמָּה", "שֶׁכִּיבֵּשׁ", "יְהוֹשֻׁעַ", "כִּיבֵּשׁ", "זֶה.", "תַּנָּא", "רִבִּי", "סִידוֹר", "מְסַיֵיעַ", "לְרִבִּי", "מָנָא", "יָמִים", "קַלִּים", "עָשׂוּ", "יִשְׂרָאֵל", "בְּאוֹתָהּ", "הָאָרֶץ."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution1.drop 26).take 3 = ["אָמַר", "רִבִּי", "יְהוּדָה"]) else
  if p = «jonah» then decide ((attribution8.drop 47).take 3 = ["יוֹנָה", "בֶּן", "אֲמִתַּי"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution8.drop 54).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  false

theorem strongerReading {α : Type} (a b : α → Prop)
    (h : restoration «joshua» «yerovam-(son-of-jehoash)» a b) :
    (participant «jonah» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((∃ x, b x ∧ ¬ a x) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨x,hb,ha⟩ rfl
    exact ha hb
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    funext x
    exact propext ⟨h.2.2 x,fun k => Classical.byContradiction fun n => no ⟨x,k,n⟩⟩

def brief {α : Type} (witness reader : Person) (b durable : α → Prop) :=
  witness = «rebbi-sidor» ∧ reader = «rabbi-mana-(i)» ∧ ∃ x, b x ∧ ¬ durable x

theorem bridgeNeeded {α : Type} (a b durable : α → Prop)
    (k : brief «rebbi-sidor» «rabbi-mana-(i)» b durable)
    (prior : Covers a durable) : (participant «jonah» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (∃ x, b x ∧ ¬ a x) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨_,_,x,h,e⟩ := k
  exact ⟨x,h,fun t => e (prior x t)⟩

theorem briefAlone :
    (participant «jonah» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (∃ a durable : Bool → Prop,
    restoration «joshua» «yerovam-(son-of-jehoash)» a a ∧
    brief «rebbi-sidor» «rabbi-mana-(i)» a durable) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => True,fun _ => False,⟨rfl,rfl,fun _ h => h⟩,rfl,rfl,true,trivial,id⟩

def due (teacher : Person) (inbound outbound : Nat) :=
  if teacher = «rabbi-eliezer-b-hyrcanus» then inbound + outbound else inbound

theorem exportGap (i o : Nat) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    (due «rabbi-eliezer-b-hyrcanus» i o - due «rabbi-akiva» i o = o ∧
    (due «rabbi-eliezer-b-hyrcanus» i o = due «rabbi-akiva» i o ↔ o = 0)) := by
  refine ⟨by decide, ?_⟩
  simp [due,«rabbi-akiva»,«rabbi-eliezer-b-hyrcanus»]

end Talmud.BoundaryRestoration
