import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
Jerusalem Talmud Taanit 4:5:4–6 and Rosh Hashanah 18b:4–8.
SOURCE: distinguish the narrative about the first siege from the
later arrival of news. The date of the fourth fast differs between
the texts. The dates modeled are those of the two expositions.
The Yerushalmi's quotation about the news has a month variant.
We use the explicit identification of the fast as 5 Tevet.
-/
namespace Talmud.FastOrder
open Catalog

inductive Text | bavli | yerushalmi deriving DecidableEq
inductive Fast | fourth | fifth | seventh | tenth deriving DecidableEq
open Fast

inductive Event
  | siege | breach | temple | loss (p : Person) | report (prophet : Person)
  deriving DecidableEq

def month : Fast → Nat
  | fourth => 4 | fifth => 5 | seventh => 7 | tenth => 10

def day (text : Text) (speaker : Person) : Fast → Nat
  | fourth => if text = .bavli then 9 else 17
  | fifth => 9
  | seventh => 3
  | tenth => if speaker = Person.akiva then 10 else 5

def event (speaker : Person) : Fast → Event
  | fourth => .breach
  | fifth => .temple
  | seventh => .loss gedaliah
  | tenth => if speaker = Person.akiva then .siege else .report ezekiel

def supports (p : Person) := p = Person.akiva ∨ p = «shimon-bar-yochai»

def attribution5 : List String := ["וְהוֹבְקְעָה", "הָעִיר.", "כָּתוּב", "בְּתִשְׁעָה", "לַחוֹדֶשׁ", "הוֹבְקְעָה", "הָעִיר", "וְאַתְּ", "אָמַר", "הָכֵין.", "אָמַר", "רִבִּי", "תַנְחוּם", "בַּר", "חֲנִילַאי.", "קִילְקוּל", "חֶשְׁבוֹנוֹת", "יֵשׁ", "כָּאן.", "הָדָא", "הִיא", "דִכְתִיב", "וַיְהִי", "בְּעַשְׁתֵּי", "עֶשְׂרֵה", "שָׁנָה", "בְּאֶחָד", "לַחוֹדֶשׁ", "הָיָה", "דְבַר", "יי", "אֵלַי", "לֵאמֹר.", "בֶּן", "אָדָם", "יַעַן", "אֲשֶׁר", "אָמְרָה", "צּוֹר", "עַל", "יְרוּשָׁלַם", "הֶאָח.", "מָהוּ", "הֶאַח.", "אִין", "תִּימַר.", "בְּאֶחָד", "בְּאַב.", "עַדַּיִין", "לָא", "נִשְׂרַף.", "אִין", "תֵּימַר", "בְּאֶחָד", "בְּאֶלּוּל.", "[בְּ]יוֹם", "וָלַיְלָה", "נְפַק", "בַּלְדָּרָה", "מִן", "יְרוּשָׁלִַם", "וְאָתֵי", "לְצוֹר.", "אֶלָּא", "קִילְקוּל", "חֶשְׁבוֹנוֹת", "יֵשׁ", "כָּאן.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לַמֶּלֶךְ", "שֶׁהָיָה", "יוֹשֵׁב", "וּמְחַשֵּׁב", "חֶשְׁבּוֹנוֹת.", "בָּאוּ", "וְאָמְרוּ", "לוֹ.", "נִשְׁבָּה", "בִּנְךָ.", "וְנִתְקַלְקְלוֹ", "חֶשְׁבּוֹנוֹתָיו.", "אָמַר.", "יֵיעָשֶׂה", "זֶה", "רֹאשׁ", "לַחֶשְׁבוֹנוֹת.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "לַמֶּלֶךְ", "שֶׁהָיָה", "יוֹשֵׁב", "וּמְחַשֵּׁב", "חֶשְׁבּוֹנוֹתָיו.", "בָּאוּ", "וְאָמְרוּ", "לוֹ.", "נִשְׁבָּה", "בִּנְךָ", "וְנִתְקַדֵּשׁ.", "אָמַר.", "יֵיעָשֶׂה", "זֶה", "רֹאשׁ", "לַחֶשְׁבוֹנוֹת.", "רִבִּי", "מָנָא", "בָעִי.", "נִיחָא", "נִתְקַלְקְלוֹ", "לְשֶׁעָבַר.", "דִּילְמָא", "לְהַבָּא.", "בֵּין", "כְּמָאן", "דְּאָמַר.", "בַּתִּשְׁעָה", "לַחוֹדֶשׁ.", "בֵּין", "כְּמָאן", "דְּאָמַר.", "בְּשִׁבְעָה", "עָשָׂר.", "[מַה", "בֵינִיהוֹן.]", "עֶשְׂרִים", "וְאֶחָד", "יוֹם", "מִיּוֹם", "שְׁהוֹבְקְעָה", "הָעִיר", "וְעַד", "יוֹם", "שֶׁחָרַב", "בֵּית", "הַמִּקְדָּשׁ.", "אָמַר", "רִבִּי", "אָבוּנָה.", "סִימָנָא", "מַקֵּל", "שָׁקֵד", "אֲנִי", "רוֹאֶה.", "מָה", "הַלּוּז", "הַזֶּה", "מִשֶּׁהוּא", "מוֹצִיא", "אֶת", "נִיצּוֹ", "וְעַד", "שֶׁהוּא", "גוֹמֵר", "אֶת", "פֵּירוֹתָיו", "עֶשְׂרִים", "וְאֶחָד", "יוֹם.", "כָּךְ", "מִיּוֹם", "שְׁהוֹבְקְעָה", "הָעִיר", "וְעַד", "יוֹם", "שֶׁחָרַב", "הַבַּיִת", "עֶשְׂרִים", "וְאֶחָד", "יוֹם.", "מָאן", "דְּאָמַר.", "בַּתִּשְׁעָה", "לַחוֹדֶשׁ.", "(בְּשִׁבְעָה", "עָשָׂר)", "[בְּאֶחָד]", "בְּאַב", "חָרַב", "הַבַּיִת.", "מָאן", "דְּאָמַר", "בְּשִׁבְעָה", "עָשָׂר.", "בְּתִשְׁעָה", "בְאַב", "חָרַב", "הַבַּיִת."]
def attribution6 : List String := ["תַּנֵּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי.", "עֲקִיבָה", "רִבִּי", "הָיָה", "דוֹרֵשׁ.", "כֹּה", "אָמַר", "יי", "צְבָאוֹת", "צוֹם", "הָרְבִיעִי", "וְצוֹם", "הַחֲמִישִׁי", "וְצוֹם", "הַשְּׁבִיעִי", "וְצוֹם", "הָעֲשִׂירִי", "וגו׳.", "צוֹם", "הָרְבִיעִי", "זֶה", "שִׁבְעָה", "עָשָׂר", "בַּתַּמּוּז.", "יוֹם", "שֶׁנִּשְׁתַּבְּרוּ", "הַלּוּחוֹת.", "וּבָטַל", "הַתָּמִיד.", "וְהוֹבְקְעָה", "הָעִיר.", "וְשָׂרַף", "אַפּוֹסְטוֹמוֹס", "אֶת", "הַתּוֹרָה.", "וְהֶעֱמִיד", "צֶלֶם", "בַּהֵיכָל.", "צוֹם", "הַחֲמִישִׁי.", "זֶה", "תִשְׁעָה", "בְאַב.", "שֶׁבּוֹ", "חָרַב", "הַבַּיִת", "בָּרִאשׁוֹנָה", "וּבַשְּׁנִיָיה.", "צוֹם", "הַשְּׁבִיעִי", "זֶה", "שְׁלֹשָׁה", "בַתִּשְׁרֵי.", "יוֹם", "שֶׁנֶּהֱרַג", "בּוֹ", "גְּדַלְיָה", "בֶּן", "אֲחִיקָם.", "צוֹם", "הָעֲשִׂירִי.", "זֶה", "עֲשָׂרָה", "בַטֵּבֵת.", "שֶׁבּוֹ", "סָמַךְ", "מֶלֶךְ", "בָּבֶל", "עַל", "יְרוּשָׁלִַם.", "הָדָא", "הִיא", "דִכְתִיב", "וַיְהִי", "דְבַר", "יי", "אֵלַי", "בַּשָּׁנָה", "הַתְּשִׁיעִית", "בַּחֹדֶשׁ", "הָעֲשִׂירִי", "בֶּעָשׂוֹר", "לַחוֹדֶשׁ", "לֵאמֹר", "בֶּן", "אָדָם", "כְּתָב", "לְךָ", "אֶת", "שֵׁם", "הַיּוֹם", "אֶת", "עֶצֶם", "הַיּוֹם", "הַזֶּה", "סָמַךְ", "מֶלֶךְ", "בָּבֶל", "עַל", "יְרוּשָׁלַם.", "וַאֲנִי", "אוֹמֵר.", "צוֹם", "הָעֲשִׂירִי", "זֶה", "חֲמִשָׁה", "בַטֵּבֵת.", "יוֹם", "שֶׁבָּאָת", "שְׁמוּעָה", "לַגּוֹלָה.", "הָדָא", "הִיא", "דִכְתִיב", "וַיְהִי", "בִּ[ע]שְׁתֵּי", "עֶשְׂרֵה", "שָׁנָה", "בָּחֲמִישִׁי", "בַּחֲמִשָּׁה", "לַחוֹדֶשׁ", "בְּגָלוּתֵינוּ", "בָּא", "אֵלַי", "הַפָּלִיט", "מִירוּשָׁלַם", "לֵאמֹר", "הוֹבְקְעָה", "הָעִיר.", "אֶלָּא", "שֶׁבִּיהוּדָה", "מִתְעַנִּין", "עַל", "הַמַּעֲשֶׂה.", "וּבַגָּלִיּוֹת", "עַל", "הַשְּׁמוּעָה.", "רִבִּי", "עֲקִיבָה", "דָרַשׁ", "רִאשׁוֹן", "אַחֲרוֹן", "וְאַחֲרוֹן", "רִאשׁוֹן.", "וַאֲנִי", "דוֹרֵשׁ", "רִאשׁוֹן", "רִאשׁוֹן", "וְאַחֲרוֹן", "אַחֲרוֹן.", "וַאֲנִי", "רוֹאֶה", "אֶת", "דְּבָרַיי", "מִדִּבְרֵי", "רִבִּי", "עֲקִיבָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-tanchum-b-chanilai» then decide ((attribution5.drop 11).take 4 = ["רִבִּי", "תַנְחוּם", "בַּר", "חֲנִילַאי."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution5.drop 74).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution5.drop 94).take 5 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר."]) else
  if p = «mana-breach-dates» then decide ((attribution5.drop 115).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rebbi-abuna» then decide ((attribution5.drop 147).take 2 = ["רִבִּי", "אָבוּנָה."]) else
  if p = «jeremiah» then decide ((attribution5.drop 150).take 4 = ["מַקֵּל", "שָׁקֵד", "אֲנִי", "רוֹאֶה."]) else
  if p = «shimon-bar-yochai» then decide ((attribution6.drop 1).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחַי."]) else
  if p = «rabbi-akiva» then decide ((attribution6.drop 5).take 2 = ["עֲקִיבָה", "רִבִּי"]) else
  if p = «zechariah» then decide ((attribution6.drop 9).take 4 = ["כֹּה", "אָמַר", "יי", "צְבָאוֹת"]) else
  if p = «apostomos» then decide ((attribution6.drop 36).take 1 = ["אַפּוֹסְטוֹמוֹס"]) else
  if p = «gedaliah» then decide ((attribution6.drop 60).take 3 = ["גְּדַלְיָה", "בֶּן", "אֲחִיקָם."]) else
  if p = «ahikam» then decide ((attribution6.drop 61).take 2 = ["בֶּן", "אֲחִיקָם."]) else
  if p = «nebuchadnezzar» then decide ((attribution6.drop 68).take 4 = ["שֶׁבּוֹ", "סָמַךְ", "מֶלֶךְ", "בָּבֶל"]) else
  if p = «ezekiel» then decide ((attribution6.drop 125).take 4 = ["בְּגָלוּתֵינוּ", "בָּא", "אֵלַי", "הַפָּלִיט"]) else
  false

theorem dates_across_texts (p : Person) (hp : supports p) (f : Fast) :
    (participant «rabbi-tanchum-b-chanilai» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «mana-breach-dates» = true ∧
     participant «rebbi-abuna» = true ∧
     participant «jeremiah» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «zechariah» = true ∧
     participant «apostomos» = true ∧
     participant «gedaliah» = true ∧
     participant «ahikam» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «ezekiel» = true) ∧
    (day .bavli p f ≠ day .yerushalmi p f ↔ f = fourth) := by
  refine ⟨by decide, ?_⟩
  rcases hp with rfl | rfl <;> cases f <;> decide

theorem dates_across_teachers (w : Text) (f : Fast) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «zechariah» = true ∧
     participant «apostomos» = true ∧
     participant «gedaliah» = true ∧
     participant «ahikam» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «ezekiel» = true) ∧
    (day w Person.akiva f ≠ day w «shimon-bar-yochai» f ↔ f = tenth) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem same_middle (f : Fast) :
    day .bavli Person.akiva f = day .yerushalmi «shimon-bar-yochai» f ↔
    f = fifth ∨ f = seventh := by
  cases f <;> decide

theorem gedaliah_date (f : Fast) (p : Person) (w : Text) :
    event p f = .loss gedaliah ↔ month f = 7 ∧ day w p f = 3 := by
  cases f <;> simp [event,month,day]
  split <;> simp

theorem fifth_of_tevet (f : Fast) (p : Person) (hp : supports p) (w : Text) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «zechariah» = true ∧
     participant «apostomos» = true ∧
     participant «gedaliah» = true ∧
     participant «ahikam» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «ezekiel» = true) ∧
    (event p f = .report ezekiel ↔
    p = «shimon-bar-yochai» ∧ month f = 10 ∧ day w p f = 5) := by
  refine ⟨by decide, ?_⟩
  rcases hp with rfl | rfl <;> cases f <;> cases w <;> decide

theorem day_number_ambiguous (p : Person) :
    fourth ≠ fifth ∧ day .bavli p fourth = day .bavli p fifth ∧
    day .yerushalmi p fourth ≠ day .yerushalmi p fifth := by
  simp [day]

/- MODELING: the only chronological inputs are the strict inequalities
   in this reading. No year lengths, absolute dates or durations. -/
structure Timeline where
  atEvent : Event → Nat
  siegeFirst : atEvent .siege < atEvent .breach
  followed : atEvent .breach < atEvent .temple
  later : atEvent .temple < atEvent (.loss gedaliah)
  last : atEvent (.loss gedaliah) < atEvent (.report ezekiel)

def increasing (t : Timeline) (p : Person) :=
  ∀ f g, month f < month g → t.atEvent (event p f) < t.atEvent (event p g)

theorem akiva_inversions (t : Timeline) (f g : Fast) (h : month f < month g) :
    t.atEvent (event Person.akiva g) < t.atEvent (event Person.akiva f) ↔ g = tenth := by
  have a := t.siegeFirst
  have b := t.followed
  have c := t.later
  cases f <;> cases g <;> simp [month,event] at * <;> omega

theorem shimon_preserves_order (t : Timeline) : increasing t «shimon-bar-yochai» := by
  have b := t.followed
  have c := t.later
  have d := t.last
  intro f g h
  cases f <;> cases g <;>
    simp [month,event,show «shimon-bar-yochai» ≠ Person.akiva by decide] at * <;> omega

theorem identify_reading (t : Timeline) (p : Person) (hp : supports p) :
    (participant «shimon-bar-yochai» = true ∧
     participant «rabbi-akiva» = true ∧
     participant «zechariah» = true ∧
     participant «apostomos» = true ∧
     participant «gedaliah» = true ∧
     participant «ahikam» = true ∧
     participant «nebuchadnezzar» = true ∧
     participant «ezekiel» = true) ∧
    (increasing t p ↔ p = «shimon-bar-yochai») := by
  refine ⟨by decide, ?_⟩
  rcases hp with rfl | rfl
  · have q := akiva_inversions t fourth tenth (by decide)
    constructor
    · intro h
      exact False.elim (Nat.lt_asymm (h fourth tenth (by decide)) (q.mpr rfl))
    · intro e
      exact False.elim ((by decide : Person.akiva ≠ «shimon-bar-yochai») e)
  · exact ⟨fun _ => rfl, fun _ => shimon_preserves_order t⟩

def exampleTimeline : Timeline where
  atEvent e := match e with
    | .siege => 0 | .breach => 1 | .temple => 2 | .loss _ => 3 | .report _ => 4
  siegeFirst := by decide
  followed := by decide
  later := by decide
  last := by decide
end Talmud.FastOrder
