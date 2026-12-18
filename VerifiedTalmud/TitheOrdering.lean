import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 1:4:5–7. Separate prospective permission from completed
validity. The next two paragraphs concern produce with definite obligations.
MODEL: distinct event times, and only the order test for the two tithes.
-/

namespace Talmud.TitheOrdering
open Catalog

def passes (teacher : Person) (completed : Prop) (first second : Nat) :=
  (teacher = «rabbi-yehoshua-b-levi» ∧ (first < second ∨ completed)) ∨
  teacher = «rabbi-yochanan-b-napacha»

def attribution5 : List String := ["אִם", "הִקְדִּים", "מִשֵּׁנִי", "לָרִאשׁוֹן", "אֵין", "בְּכָךְ", "כְּלוּם", "בְּשֶׁעָבַר", "הָא", "בַּתְּחִילָּה", "לֹא.", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיא", "בַּר", "וָוא", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מוּתָּר", "לְהַקְדִּים", "שֵׁנִי", "לָרִאשׁוֹן", "בִּדְמַאי.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "לֹא", "יַעֲשֶׂה", "וְאִם", "עָשָׂה", "מַה", "שֶׁעָשָׂה", "עָשׂוּי."]
def attribution7 : List String := ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "פּוֹטֵר", "הוּא", "אָדָם", "אֶת", "טִבְלוֹ", "בִּסְאָה", "אַחַת", "שֶׁל", "טֵבֵל.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "מֵבִיא", "סְאָה", "אַחַת", "שֶׁל", "טֵבֵל", "וְעוֹשֶׂה", "אוֹתָהּ", "שֵׁנִי", "וּפוֹדֶה", "אוֹתָהּ", "וְחוֹזֵר", "וְעוֹשֶׂה", "אוֹתָהּ", "תְּרוּמַת", "מַעֲשֵׂר", "לְמָקוֹם", "אַחֵר.", "נְחַת", "עוּלָּא", "לְתַמָּן", "וְאָמְרָהּ", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "וְחָבְרוּן", "עֲלוֹי.", "הָתִיב", "רַב", "שֵׁשֶׁת", "וְהָא", "מַתְנִיתָא", "פְלִיגָא", "הָיוּ", "לְפָנָיו", "שְׁתֵּי", "כַּלְכָּלוֹת", "שֶׁל", "טֵבֵל.", "וְתַנִּי", "עֲלָהּ", "נוֹטֵל", "מִן", "הַשְׁנִיָיה", "שְׁנֵי", "תְּאֵינִים", "וּשְׁנֵי", "עִישּׂוּרִין", "וְעִישּׂוּרוֹ", "שֶׁל", "עִישּׂוּר.", "וְיִטּוֹל", "שְׁתֵּי", "תְּאֵנִים", "וְיַעֲשֶׂה", "אוֹתָן", "שֵׁנִי", "וְיִפְדֶּם", "וְיַחְזוֹר", "וְיַעֲשֵׂם", "תְּרוּמַת", "מַעֲשֵׂר", "לְמָקוֹם", "אַחֵר.", "אָמַר", "רִבִּי", "מָנָא", "וְאֵין", "שֵׁנִי", "שֶׁבְּרִאשׁוֹנָה", "טָבוּל", "לְרִאשׁוֹן", "שֶׁבִּשְׁנִיָיה.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "תַּמָּן", "כְּדֵי", "שֶׁהוּא", "טוֹבֵל", "לָרִאשׁוֹן", "וְלַשֵּׁנִי.", "בְּרַם", "הָכָא", "שֵׁנִי", "שֶׁנִּיתְקַן", "מַחְמַת", "רִאשׁוֹן", "אַתְּ", "חוֹזֵר", "וְעוֹשֶׂה", "אוֹתוֹ", "רִאשׁוֹן."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((attribution5.drop 11).take 7 = ["רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיא", "בַּר", "וָוא"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((attribution5.drop 14).take 4 = ["דְּרִבִּי", "חִיָיא", "בַּר", "וָוא"]) else
  if p = «rabbi-chiyya» then decide ((attribution5.drop 18).take 3 = ["רִבִּי", "חִיָיא", "בְשֵׁם"]) else
  if p = «ulla-bar-yishmael» then decide ((attribution7.drop 0).take 3 = ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution7.drop 0).take 6 = ["עוּלָּא", "בַּר", "יִשְׁמָעֵאל", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «mana-demai-first-chapter» then decide ((attribution7.drop 82).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution7.drop 91).take 2 = ["רִבִּי", "חֲנַנְיָה"]) else
  false

theorem witness (done : Prop) (x y : Nat) (h : x ≠ y) :
    (participant «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chiyya» = true) ∧
    ((passes «rabbi-yochanan-b-napacha» done x y ∧
      ¬passes «rabbi-yehoshua-b-levi» done x y) ↔ ¬done ∧ y < x) := by
  refine ⟨by decide, ?_⟩
  simp [passes, «rabbi-yochanan-b-napacha», «rabbi-yehoshua-b-levi»]
  grind

def reports (speaker : Person) (test : Prop → Nat → Nat → Prop) :=
  speaker = «rebbi-jacob-b-aha-b-idi» ∧ test = passes «rabbi-yehoshua-b-levi»

theorem noTimingBlindRule (test : Prop → Nat → Nat → Prop)
    (h : reports «rebbi-jacob-b-aha-b-idi» test) :
    (participant «rabbi-abba-b-r-hiyya-b-abba» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-chiyya» = true) ∧
    (¬ ∃ f : Nat → Nat → Prop, ∀ d x y, test d x y ↔ f x y) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f, eq⟩
  have early := eq False 2 1
  have late := eq True 2 1
  rw [h.2] at early late
  simp [passes, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»] at early late
  grind

def designates (owner : Person) (first second : Nat) :=
  owner = «rebbi-yossi-b-shaul» ∧ second < first

theorem designationCompatible (first second : Nat)
    (h : designates «rebbi-yossi-b-shaul» first second) :
    ∃ liftFirst liftSecond : Nat, first < liftFirst ∧ second < liftSecond ∧
      liftFirst < liftSecond := by
  unfold designates at h
  exact ⟨first+1, first+2, by omega, by omega, by omega⟩

def sufficient (questioner : Person) (reuse : Prop) (batches figs : Nat) :=
  questioner = «rav-sheshet» ∧ 2*batches ≤ figs ∧
    (reuse ∨ 100*figs ≥ (200+20+1)*batches)

theorem gap (budget : Nat) :
    (participant «ulla-bar-yishmael» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((sufficient «rav-sheshet» True 1 budget ∧
    ¬sufficient «rav-sheshet» False 1 budget) ↔ budget = 2) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]
  omega

theorem repeatedDeficit (batches whole : Nat) :
    (participant «ulla-bar-yishmael» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «mana-demai-first-chapter» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (sufficient «rav-sheshet» False batches (2*batches+whole) ↔
      100*whole ≥ 21*batches) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient]
  omega

end Talmud.TitheOrdering
