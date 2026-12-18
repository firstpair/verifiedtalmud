import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EngagementFeast
open Catalog
set_option autoImplicit false

/-! Contrast the report about Friday with its subsequent gloss.
No blanket permission for a feast on the Ninth of Av follows. -/
inductive Occasion where | friday | ninth
def witness : Occasion → Person
  | .friday => «rebbi-abba-b-cohen»
  | .ninth => «shmuel-(amora)»

def status (o : Occasion) (feast : Bool) : Option Bool :=
  match o, feast with
  | _, false => some true
  | .friday, true => some false
  | .ninth, true => none

def attribution3 : List String := ["רִבִּי", "בָּא", "בַּר", "כֹהֵן", "אָמַר", "קוֹמֵי", "רִבִּי", "יָסָא", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי.", "אָסוּר", "לְאָרֵס", "אִשָּׁה", "בְעֶרֶב", "שַׁבָּת.", "הָדָא", "דְאַתְּ", "אָמַר.", "שֶׁלֹּא", "לַעֲשׂוֹת", "סְעוּדַת", "אֵירוּסִין.", "הָא", "לְאָרֵס", "יְאָרֵס.", "שְׁמוּאֵל", "אָמַר.", "אֲפִילוּ", "בְתִשְׁעָה", "בְאַב", "יְאָרֵס.", "שֶׁלֹּא", "יְקַדְּמֶנּוּ", "אַחֵר.", "מִחְלְפָה", "שִׁיטָּתֵיהּ", "דִּשְׁמוּאֵל.", "תַּמָּן", "הוּא", "אָמַר.", "אֱלֹהִים", "מוֹשִׁיב", "יְחִידִים", "בַּיְתָה.", "בְּמֹאזְנַיִם", "לַעֲלוֹת", "הֵמָּה", "מֵהֶבֶל", "יָחַד.", "וָכָא", "הוּא", "אָמַר", "הָכֵין.", "אֶלָּא", "שֶׁלֹּא", "יְקַדְּמֶנּוּ", "אַחֵר", "בִּתְפִילָּה.", "אֲפִילוּ", "כֵן", "לֹא", "קַיְימָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((attribution3.drop 5).take 3 = ["קוֹמֵי", "רִבִּי", "יָסָא"]) else
  if p = «rav-aha» then decide ((attribution3.drop 8).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yaakov-b-idi» then decide ((attribution3.drop 11).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי."]) else
  if p = «rebbi-abba-b-cohen» then decide ((attribution3.drop 0).take 4 = ["רִבִּי", "בָּא", "בַּר", "כֹהֵן"]) else
  if p = «shmuel-(amora)» then decide ((attribution3.drop 30).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  false

theorem act (o : Occasion) (f : Bool) :
    (participant «rabbi-assi» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (status o f = some true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

theorem limit (o : Occasion) :
    (participant «rabbi-assi» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (status o true = none ↔ witness o = «shmuel-(amora)») := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem distinguish (o : Occasion) :
    (participant «rabbi-assi» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-abba-b-cohen» = true) ∧
    (status o false ≠ status o true ∧ status o true ≠ none ↔
      witness o = «rebbi-abba-b-cohen») := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem cannot_identify :
    (participant «rabbi-assi» = true ∧
     participant «rav-aha» = true ∧
     participant «rabbi-yaakov-b-idi» = true ∧
     participant «rebbi-abba-b-cohen» = true ∧
     participant «shmuel-(amora)» = true) ∧
    (¬ ∃ f : Option Bool → Person, ∀ o, f (status o false) = witness o) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩
  exact (by decide : «shmuel-(amora)» ≠ «rebbi-abba-b-cohen»)
    ((h .ninth).symm.trans (h .friday))

def consistent (forestall permanent : Prop) :=
  forestall ∧ (forestall → ¬permanent)

theorem temporary (p : Prop) :
    (participant «shmuel-(amora)» = true) ∧
    ((∃ f, consistent f p) ↔ ¬p) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨f,a,b⟩
    exact b a
  · exact fun n => ⟨True,trivial,fun _ => n⟩

end Talmud.EngagementFeast
