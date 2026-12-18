import VerifiedTalmud.Catalog

/-!
Sanhedrin 90a:17 and Jerusalem Sanhedrin 10:2:1,14.
The lists record the exclusions in a particular text. A change to one entry
is a minimal reconstruction of the objection, not a judgment on anyone.
Sanhedrin 103a:2 uses Ahab's entire reign as a measure within Manasseh's.
-/
namespace Talmud.ReturningKings
open Catalog

def west := [«ahab», «yerovam-(son-of-nebat)», «menasseh-(king-of-judah)»]
def east := [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»]
def others := [«balaam», «doeg», «achitofel», «gechazi»]

def westWords : List String := ["משנה:", "שְׁלשָׁה", "מְלָכִים", "וְאַרְבָּעָה", "הֶדְיוֹטוֹת", "אֵין", "לָהֶם", "חֵלֶק", "לָעוֹלָם", "הַבָּא.", "שְׁלשָׁה", "מְלָכִים", "אַחְאָב", "יָרָבְעָם", "מְנַשֶּׁה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מְנַשֶּׁה", "יֶשׁ", "לוֹ", "חֵלֶק", "לָעוֹלָם", "הַבָּא", "שֶׁנֶּאֱמַר", "וַיִּתְפַּלֵּל", "אֵלָיו", "וַיֵּעָתֶר", "לוֹ", "וַיִּשְׁמַע", "תְּחִנָּתוֹ", "וַיְשִׁיבֵהוּ", "יְרוּשָׁלַיִם", "לְמַלְכוּתוֹ.", "אָמְרוּ", "לוֹ", "לְמַלְכוּתוֹ", "הֱשִׁיבוֹ.", "לֹא", "הֱשִׁיבוֹ", "לְחַיֵּי", "הָעוֹלָם", "הַבָּא.", "אַרְבָּעָה", "הֶדְיוֹטוֹת", "בִּלְעָם", "וְדוֹאֵג", "אֲחִיתֹפֶל", "וְגֵחֲזִי:"]
def eastWords : List String := ["שלשה", "מלכים", "וארבעה", "הדיוטות", "אין", "להן", "חלק", "לעולם", "הבא", "שלשה", "מלכים", "ירבעם", "אחאב", "ומנשה", "ר'", "יהודה", "אומר", "מנשה", "יש", "לו", "חלק", "לעולם", "הבא", "שנאמר", "(דברי", "הימים", "ב", "לג,", "יג)", "ויתפלל", "אליו", "וישמע", "תחנתו", "וישיבהו", "ירושלים", "למלכותו", "אמרו", "לו", "למלכותו", "השיבו", "ולא", "לחיי", "העולם", "הבא", "השיבו", "ארבעה", "הדיוטות", "בלעם", "ודואג", "ואחיתופל", "וגחזי:"]
def teaching : List String := ["א\"ר", "יוחנן", "כל", "האומר", "מנשה", "אין", "לו", "חלק", "לעוה\"ב", "מרפה", "ידיהן", "של", "בעלי", "תשובה", "דתני", "תנא", "קמיה", "דר'", "יוחנן", "מנשה", "עשה", "תשובה", "(ל)", "שלשים", "ושלש", "שנים", "דכתיב", "(מלכים", "ב", "כא,", "א)", "בן", "שתים", "עשרה", "שנה", "מנשה", "במלכו", "וחמשים", "וחמש", "שנה", "מלך", "בירושלים", "ויעש", "(הרע)", "[אשרה]", "כאשר", "עשה", "אחאב", "מלך", "ישראל", "כמה", "מלך", "אחאב", "עשרין", "ותרתין", "שנין", "מנשה", "כמה", "מלך", "חמשים", "וחמש", "דל", "מינייהו", "עשרים", "ותרתין", "פשו", "להו", "תלתין", "ותלת"]
def witness (authority : Person) := authority = «rabbi-yochanan-b-napacha» ∧ teaching.take 2 = ["א\"ר", "יוחנן"]
def dissent (critic subject : Person) := critic = «rabbi-yehudah-b-ilai» ∧ subject = «menasseh-(king-of-judah)» ∧
  (eastWords.drop 14).take 4 = ["ר'", "יהודה", "אומר", "מנשה"] ∧
  (westWords.drop 15).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "מְנַשֶּׁה"]

theorem collation :
    (west = [«ahab», «yerovam-(son-of-nebat)», «menasseh-(king-of-judah)»] ∧
     east = [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»] ∧
     others = [«balaam», «doeg», «achitofel», «gechazi»]) ∧
    (west ++ others ≠ east ++ others ∧
    (west ++ others).Perm (east ++ others)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, List.Perm.swap _ _ _⟩

theorem seven :
    (west = [«ahab», «yerovam-(son-of-nebat)», «menasseh-(king-of-judah)»] ∧
     east = [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»] ∧
     others = [«balaam», «doeg», «achitofel», «gechazi»]) ∧
    ((east ++ others).Nodup ∧ east.length = 3 ∧ others.length = 4 ∧
    (west ++ others).Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem commoners (p : Person) :
    (east = [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»]) ∧
    ((p ∈ west ++ others ∧ p ∉ east) ↔
    p = «balaam» ∨ p = «doeg» ∨ p = «achitofel» ∨ p = «gechazi») := by
  refine ⟨by decide, ?_⟩
  have disjoint := (List.nodup_append.mp seven.2.1).2.2
  rw [collation.2.2.mem_iff, List.mem_append]
  suffices (p ∈ east ∨ p ∈ others) ∧ p ∉ east ↔ p ∈ others by simpa [others] using this
  exact ⟨fun ⟨h,k⟩ => h.resolve_left k, fun h => ⟨.inr h, fun k => disjoint p k p h rfl⟩⟩

def excludes (critic p : Person) :=
  p ∈ west ++ others ∧ ¬(critic = «rabbi-yehudah-b-ilai» ∧ p = «menasseh-(king-of-judah)»)

theorem point_of_dispute (p : Person) :
    (p ∈ east ++ others ∧ ¬excludes «rabbi-yehudah-b-ilai» p) ↔
    p = «menasseh-(king-of-judah)» := by
  rw [← collation.2.2.mem_iff]
  constructor
  · rintro ⟨h,k⟩
    apply Classical.byContradiction
    intro e
    exact k ⟨h,fun a => e a.2⟩
  · rintro rfl
    exact ⟨by decide,fun h => h.2 ⟨rfl,rfl⟩⟩

theorem remaining_kings (p : Person) :
    (east = [«yerovam-(son-of-nebat)», «ahab», «menasseh-(king-of-judah)»]) ∧
    ((p ∈ east ∧ excludes «rabbi-yehudah-b-ilai» p) ↔
    p = «ahab» ∨ p = «yerovam-(son-of-nebat)») := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨h,_,k⟩
    simp [east] at h
    rcases h with rfl|rfl|rfl
    · exact .inr rfl
    · exact .inl rfl
    · exact False.elim (k ⟨rfl,rfl⟩)
  · rintro (rfl|rfl) <;> unfold excludes <;> decide

structure Reading where
  restored : Person → Prop
  share : Person → Prop

def reply (r : Reading) := r.restored «menasseh-(king-of-judah)» ∧
  ¬r.share «menasseh-(king-of-judah)»

theorem no_general_inference (r : Reading) (h : reply r) :
    (dissent «rabbi-yehudah-b-ilai» «menasseh-(king-of-judah)») ∧
    (¬∀ p, r.restored p → r.share p) := by
  refine ⟨by unfold dissent; decide, ?_⟩
  exact fun rule => h.2 (rule _ h.1)

theorem same_verse :
    (dissent «rabbi-yehudah-b-ilai» «menasseh-(king-of-judah)») ∧
    (∃ r s : Reading, r.restored = s.restored ∧ reply r ∧
    s.share «menasseh-(king-of-judah)» ∧
    ∀ p, p ≠ «menasseh-(king-of-judah)» → (r.share p ↔ s.share p)) := by
  refine ⟨by unfold dissent; decide, ?_⟩
  let m := «menasseh-(king-of-judah)»
  exact ⟨⟨(· = m), fun _ => False⟩, ⟨(· = m), (· = m)⟩,
    rfl, ⟨rfl,id⟩, rfl, fun _ h => ⟨False.elim,h⟩⟩

theorem open_door (accepted : Person → Prop)
    (answer : ¬accepted «menasseh-(king-of-judah)» → ∀ p, ¬accepted p) :
    (∃ p, accepted p) ↔ accepted «menasseh-(king-of-judah)» := by
  constructor
  · rintro ⟨p,h⟩
    exact Classical.byContradiction fun k => answer k p h
  · exact fun h => ⟨_,h⟩

def account (years : Person → Nat) (late : Nat) :=
  years «menasseh-(king-of-judah)» = years «ahab» + late

theorem division (years : Person → Nat) (late : Nat)
    (m : years «menasseh-(king-of-judah)» = 55)
    (a : years «ahab» = 22) :
    (witness «rabbi-yochanan-b-napacha») ∧
    (account years late ↔ late = 33) := by
  refine ⟨by unfold witness; decide, ?_⟩
  unfold account; omega

theorem longer_period (years : Person → Nat) (late : Nat) (h : account years late) :
    years «ahab» < late ↔ 2 * years «ahab» < years «menasseh-(king-of-judah)» := by
  unfold account at h
  omega

end Talmud.ReturningKings
